#!/usr/bin/env python3
"""Generate cohesive, Quanta-style 300-DPI PNG visual explainers for the Paper 2 blog post."""

from __future__ import annotations

import csv
import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import (
    Circle,
    FancyArrowPatch,
    FancyBboxPatch,
    Polygon,
    Rectangle,
    Wedge,
)
import numpy as np

# ── Paths ──────────────────────────────────────────────────────────────────────
REPO = Path(__file__).resolve().parent.parent
DATA = REPO / "data"
OUT = REPO / "blog" / "images"
OUT.mkdir(parents=True, exist_ok=True)

# ── Cohesive Workshop Editorial Palette ────────────────────────────────────────
BG = "#FAF7F2"         # Warm ivory parchment
CARD = "#FFFFFF"       # Clean card white
BORDER = "#DDD4C6"     # Subtle warm border
INK = "#1E2430"        # Deep charcoal ink
MUTED = "#5E6673"      # Slate muted text
TERRA = "#D45D27"      # Terracotta amber (lopsided / distinct / redshift)
TERRA_LT = "#FDF0E8"
TEAL = "#157A74"       # Workshop teal (balanced / certified / Airy)
TEAL_LT = "#E7F5F4"
BRASS = "#C28E20"      # Antique brass gold (hinges / strings / fold)
BRASS_LT = "#FBF4E2"
BERRY = "#B63259"      # Deep crimson/berry (Riemann zeros / poles / cuts)
BERRY_LT = "#FCEBF0"
WOOD = "#E9CFA4"       # Wooden disk fill
WOOD_EDGE = "#8C6239"  # Wooden disk outline
SHADOW = "#E7E0D5"

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "axes.edgecolor": BORDER,
    "axes.linewidth": 1.0,
    "figure.facecolor": BG,
    "axes.facecolor": CARD,
    "savefig.facecolor": BG,
    "text.color": INK,
    "axes.labelcolor": INK,
    "xtick.color": MUTED,
    "ytick.color": MUTED,
})


def add_card(ax, x, y, w, h, fc=CARD, ec=BORDER, lw=1.6, radius=0.03, shadow=True, zorder=1):
    if shadow:
        sh = FancyBboxPatch(
            (x + 0.008, y - 0.010), w, h,
            boxstyle=f"round,pad=0,rounding_size={radius}",
            facecolor=SHADOW, edgecolor="none", alpha=0.65, zorder=zorder - 0.2,
        )
        ax.add_patch(sh)
    box = FancyBboxPatch(
        (x, y), w, h,
        boxstyle=f"round,pad=0,rounding_size={radius}",
        facecolor=fc, edgecolor=ec, linewidth=lw, zorder=zorder,
    )
    ax.add_patch(box)
    return box


def draw_wood_disk(ax, x, y, label="2", r=0.032, fc=WOOD, ec=WOOD_EDGE, text_color=INK,
                   fontsize=10, zorder=6):
    c = Circle((x, y), r, facecolor=fc, edgecolor=ec, linewidth=1.6, zorder=zorder)
    ax.add_patch(c)
    ax.text(x, y - 0.001, str(label), ha="center", va="center",
            fontsize=fontsize, fontweight="bold", color=text_color, zorder=zorder + 1)


def draw_tree(ax, shape_id, cx, cy, sx=0.14, sy=0.14, labels=("2", "2", "2", "2"),
              root_color=INK, edge_color=INK, leaf_r=0.028, fontsize=9.5,
              show_hinges=False, leaf_colors=None, cut_root=False):
    """
    Draw one of the 5 binary trees on 4 leaves centered around (cx, cy).
    shape_id:
      0: 2 x ((2x2) x 2)
      1: 2 x (2 x (2x2))
      2: (2x2) x (2x2)      [balanced]
      3: ((2x2) x 2) x 2
      4: (2 x (2x2)) x 2
    """
    # Coordinates in normalized [-1, 1] x [0, 1] space
    trees = {
        0: {
            "nodes": {"r": (0.0, 1.0), "l0": (-0.70, 0.55), "n1": (0.42, 0.62),
                      "n2": (0.08, 0.28), "l3": (0.80, 0.22),
                      "l1": (-0.25, -0.05), "l2": (0.38, -0.05)},
            "edges": [("r", "l0"), ("r", "n1"), ("n1", "n2"), ("n1", "l3"), ("n2", "l1"), ("n2", "l2")],
            "leaves": ["l0", "l1", "l2", "l3"],
            "internals": ["r", "n1", "n2"],
        },
        1: {
            "nodes": {"r": (0.0, 1.0), "l0": (-0.70, 0.55), "n1": (0.42, 0.62),
                      "l1": (0.05, 0.22), "n2": (0.72, 0.28),
                      "l2": (0.42, -0.05), "l3": (0.98, -0.05)},
            "edges": [("r", "l0"), ("r", "n1"), ("n1", "l1"), ("n1", "n2"), ("n2", "l2"), ("n2", "l3")],
            "leaves": ["l0", "l1", "l2", "l3"],
            "internals": ["r", "n1", "n2"],
        },
        2: {
            "nodes": {"r": (0.0, 1.0), "n1": (-0.52, 0.52), "n2": (0.52, 0.52),
                      "l0": (-0.84, 0.05), "l1": (-0.20, 0.05),
                      "l2": (0.20, 0.05), "l3": (0.84, 0.05)},
            "edges": [("r", "n1"), ("r", "n2"), ("n1", "l0"), ("n1", "l1"), ("n2", "l2"), ("n2", "l3")],
            "leaves": ["l0", "l1", "l2", "l3"],
            "internals": ["r", "n1", "n2"],
        },
        3: {
            "nodes": {"r": (0.0, 1.0), "n1": (-0.42, 0.62), "l3": (0.70, 0.55),
                      "n2": (-0.72, 0.28), "l2": (-0.05, 0.22),
                      "l0": (-0.98, -0.05), "l1": (-0.42, -0.05)},
            "edges": [("r", "n1"), ("r", "l3"), ("n1", "n2"), ("n1", "l2"), ("n2", "l0"), ("n2", "l1")],
            "leaves": ["l0", "l1", "l2", "l3"],
            "internals": ["r", "n1", "n2"],
        },
        4: {
            "nodes": {"r": (0.0, 1.0), "n1": (-0.42, 0.62), "l3": (0.70, 0.55),
                      "l0": (-0.80, 0.22), "n2": (-0.08, 0.28),
                      "l1": (-0.38, -0.05), "l2": (0.25, -0.05)},
            "edges": [("r", "n1"), ("r", "l3"), ("n1", "l0"), ("n1", "n2"), ("n2", "l1"), ("n2", "l2")],
            "leaves": ["l0", "l1", "l2", "l3"],
            "internals": ["r", "n1", "n2"],
        },
    }
    t = trees[shape_id]
    pts = {k: (cx + vx * sx, cy + (vy - 0.45) * sy) for k, (vx, vy) in t["nodes"].items()}

    # Draw edges
    for u, v in t["edges"]:
        x1, y1 = pts[u]
        x2, y2 = pts[v]
        is_root_edge = (u == "r")
        ax.plot([x1, x2], [y1, y2],
                color=root_color if is_root_edge else edge_color,
                linewidth=2.4 if is_root_edge else 1.8,
                solid_capstyle="round", zorder=4)

    # Optional cut across root
    if cut_root:
        rx, ry = pts["r"]
        ax.plot([rx - 0.95 * sx, rx + 0.95 * sx], [ry - 0.22 * sy, ry - 0.22 * sy],
                color=BERRY, linestyle="--", linewidth=2.0, zorder=7)

    # Internal joints (or brass hinges)
    for k in t["internals"]:
        x, y = pts[k]
        if show_hinges:
            c = Circle((x, y), leaf_r * 0.52, facecolor=BRASS_LT, edgecolor=BRASS, linewidth=2.0, zorder=6)
            ax.add_patch(c)
            c2 = Circle((x, y), leaf_r * 0.16, facecolor=BRASS, edgecolor="none", zorder=7)
            ax.add_patch(c2)
        else:
            col = root_color if k == "r" else edge_color
            c = Circle((x, y), leaf_r * (0.42 if k == "r" else 0.28),
                       facecolor=col, edgecolor=CARD, linewidth=1.2, zorder=6)
            ax.add_patch(c)

    # Leaves
    for idx, k in enumerate(t["leaves"]):
        x, y = pts[k]
        fc = leaf_colors[idx] if leaf_colors else WOOD
        draw_wood_disk(ax, x, y, label=labels[idx], r=leaf_r, fc=fc,
                       ec=WOOD_EDGE, fontsize=fontsize, zorder=7)
    return pts


# ══════════════════════════════════════════════════════════════════════════════
# VISUAL 1: THE CROOKED FIVE-CARD BET ON 16 (+ 100-DISK CALLOUT)
# ══════════════════════════════════════════════════════════════════════════════
def make_01_five_card_bet():
    fig, ax = plt.subplots(figsize=(14, 7.6), dpi=300)
    ax.set_xlim(0, 14)
    ax.set_ylim(0, 7.6)
    ax.axis("off")

    # Header
    ax.text(7.0, 7.18, "The Crooked Five-Card Bet on 16",
            ha="center", va="center", fontsize=22, fontweight="bold", color=INK)
    ax.text(7.0, 6.76, "Every way to parenthesize four 2s goes on one card. Shuffle and draw. What was the last multiplication?",
            ha="center", va="center", fontsize=12.5, color=MUTED)

    # 5 cards layout
    card_w, card_h = 2.40, 3.65
    gap = 0.26
    total_w = 5 * card_w + 4 * gap
    x0 = (14.0 - total_w) / 2.0
    y0 = 2.45

    specs = [
        (0, "2 × 8", "2 × ((2×2) × 2)", "MY BET", TERRA, TERRA_LT),
        (1, "2 × 8", "2 × (2 × (2×2))", "MY BET", TERRA, TERRA_LT),
        (2, "4 × 4", "(2×2) × (2×2)", "YOUR BET", TEAL, TEAL_LT),
        (3, "8 × 2", "((2×2) × 2) × 2", "MY BET", TERRA, TERRA_LT),
        (4, "8 × 2", "(2 × (2×2)) × 2", "MY BET", TERRA, TERRA_LT),
    ]

    for i, (sid, split_lbl, expr_lbl, owner, accent, tint) in enumerate(specs):
        cx_left = x0 + i * (card_w + gap)
        cy_bot = y0 + (0.14 if sid == 2 else 0.0)
        add_card(ax, cx_left, cy_bot, card_w, card_h, fc=CARD, ec=accent, lw=2.3, radius=0.14)

        # Top owner pill
        pill_w, pill_h = 1.38, 0.36
        pill_x = cx_left + (card_w - pill_w) / 2.0
        pill_y = cy_bot + card_h - 0.50
        add_card(ax, pill_x, pill_y, pill_w, pill_h, fc=tint, ec=accent, lw=1.2, radius=0.12, shadow=False, zorder=3)
        ax.text(cx_left + card_w / 2.0, pill_y + pill_h / 2.0, owner,
                ha="center", va="center", fontsize=9.5, fontweight="bold", color=accent, zorder=4)

        # Last multiplication big title
        ax.text(cx_left + card_w / 2.0, cy_bot + card_h - 0.86, split_lbl,
                ha="center", va="center", fontsize=16, fontweight="bold", color=INK, zorder=4)

        # Tree diagram
        draw_tree(ax, sid, cx_left + card_w / 2.0, cy_bot + 1.52,
                  sx=0.88, sy=1.42, root_color=accent, edge_color=INK,
                  leaf_r=0.18, fontsize=10)

        # Formula at bottom of card
        ax.text(cx_left + card_w / 2.0, cy_bot + 0.30, expr_lbl,
                ha="center", va="center", fontsize=10, color=MUTED,
                family="DejaVu Sans Mono", zorder=4)

    # Bottom scoreboard strip (3 panels)
    by, bh = 0.42, 1.58
    # Panel 1: My bet
    add_card(ax, 0.45, by, 3.65, bh, fc=TERRA_LT, ec=TERRA, lw=1.8, radius=0.14)
    ax.text(2.275, by + 1.18, "MY BET  (2×8 or 8×2)", ha="center", va="center",
            fontsize=11.0, fontweight="bold", color=TERRA)
    ax.text(2.275, by + 0.68, "4 of 5 cards  ·  80%", ha="center", va="center",
            fontsize=14.8, fontweight="bold", color=INK)
    ax.text(2.275, by + 0.26, "Two ways to build 8, on either side", ha="center", va="center",
            fontsize=9.4, color=MUTED)

    # Panel 2: Your bet
    add_card(ax, 4.35, by, 3.45, bh, fc=TEAL_LT, ec=TEAL, lw=1.8, radius=0.14)
    ax.text(6.075, by + 1.18, "YOUR BET  (4×4)", ha="center", va="center",
            fontsize=11.0, fontweight="bold", color=TEAL)
    ax.text(6.075, by + 0.68, "1 of 5 cards  ·  20%", ha="center", va="center",
            fontsize=14.8, fontweight="bold", color=INK)
    ax.text(6.075, by + 0.26, "Only one way to make each 4", ha="center", va="center",
            fontsize=9.4, color=MUTED)

    # Panel 3: 100-disk shocker
    add_card(ax, 8.05, by, 5.50, bh, fc=BRASS_LT, ec=BRASS, lw=1.8, radius=0.14)
    ax.text(10.80, by + 1.22, "AND WITH 100 WOODEN 2s?", ha="center", va="center",
            fontsize=11.0, fontweight="bold", color=BRASS)
    ax.text(10.80, by + 0.74, "A lone 2 STILL wins:  100 / 197 = 50.76%",
            ha="center", va="center", fontsize=11.0, fontweight="bold", color=INK)
    ax.text(10.80, by + 0.28, "Beating all 98 other splits combined (97 / 197 = 49.24%)!",
            ha="center", va="center", fontsize=9.6, color=MUTED)

    fig.savefig(OUT / "01_five_card_bet.png", dpi=300, bbox_inches="tight", pad_inches=0.18)
    plt.close(fig)


# ══════════════════════════════════════════════════════════════════════════════
# VISUAL 2: SAME WOODWORK, DIFFERENT WRITING + 100-LEAF BOTTLENECK
# ══════════════════════════════════════════════════════════════════════════════
def make_02_root_cut_entanglement():
    fig, ax = plt.subplots(figsize=(14, 7.6), dpi=300)
    ax.set_xlim(0, 14)
    ax.set_ylim(0, 7.6)
    ax.axis("off")

    ax.text(7.0, 7.22, "Same Woodwork, Different Writing: Why Counting States Misleads You",
            ha="center", va="center", fontsize=20, fontweight="bold", color=INK)
    ax.text(7.0, 6.80, "Cutting a multiplication tree at the root measures quantum entanglement — and Catalan lopsidedness bottlenecks it hard.",
            ha="center", va="center", fontsize=12, color=MUTED)

    # LEFT COLUMN: 4-disk cut experiment (two stacked cards)
    lx, lw = 0.42, 6.22
    # Top left card: 16 = 2x2x2x2
    add_card(ax, lx, 3.62, lw, 2.82, fc=CARD, ec=TEAL, lw=1.9, radius=0.15)
    ax.text(lx + 0.28, 6.12, "A. Identical Primes:  16 = 2 × 2 × 2 × 2",
            ha="left", va="center", fontsize=12.5, fontweight="bold", color=TEAL)
    draw_tree(ax, 2, lx + 1.48, 4.78, sx=1.00, sy=1.40, labels=("2", "2", "2", "2"),
              root_color=TEAL, edge_color=INK, leaf_r=0.19, fontsize=10.0, cut_root=True)
    ax.text(lx + 1.48, 5.20, "✂ root cut", ha="center", va="center",
            fontsize=9.0, fontweight="bold", color=BERRY,
            bbox=dict(boxstyle="round,pad=0.18", fc=BERRY_LT, ec=BERRY, lw=0.9), zorder=8)

    ax.text(lx + 2.95, 5.56, "Possible left products:", ha="left", va="center",
            fontsize=10.5, fontweight="bold", color=INK)
    ax.text(lx + 2.95, 5.05, "• 2  (prob 2/5)\n• 4  (prob 1/5)  ← only 1 option!\n• 8  (prob 2/5)",
            ha="left", va="center", fontsize=9.8, color=MUTED, linespacing=1.45)
    add_card(ax, lx + 2.92, 3.84, 3.04, 0.56, fc=TEAL_LT, ec=TEAL, lw=1.2, radius=0.10, shadow=False, zorder=3)
    ax.text(lx + 4.44, 4.12, "Entanglement = 1.055 nats", ha="center", va="center",
            fontsize=10.2, fontweight="bold", color=TEAL, zorder=4)

    # Bottom left card: 210 = 2x3x5x7
    add_card(ax, lx, 0.48, lw, 2.86, fc=CARD, ec=TERRA, lw=1.9, radius=0.15)
    ax.text(lx + 0.28, 3.02, "B. Distinct Primes:  210 = 2 × 3 × 5 × 7",
            ha="left", va="center", fontsize=12.5, fontweight="bold", color=TERRA)
    distinct_cols = ["#F4D3A1", "#F5C6AA", "#BFE3DF", "#D9D2EE"]
    draw_tree(ax, 2, lx + 1.48, 1.66, sx=1.00, sy=1.40, labels=("2", "3", "5", "7"),
              root_color=TERRA, edge_color=INK, leaf_r=0.19, fontsize=10.0,
              leaf_colors=distinct_cols, cut_root=True)
    ax.text(lx + 1.48, 2.08, "✂ root cut", ha="center", va="center",
            fontsize=9.0, fontweight="bold", color=BERRY,
            bbox=dict(boxstyle="round,pad=0.18", fc=BERRY_LT, ec=BERRY, lw=0.9), zorder=8)

    ax.text(lx + 2.95, 2.46, "Same 5 shapes & split odds:", ha="left", va="center",
            fontsize=9.8, fontweight="bold", color=INK)
    ax.text(lx + 2.95, 1.90, "A 2-disk left branch now unlocks\n6, 10, 14, 15, 21, or 35\n(6 choices instead of just 4)!",
            ha="left", va="center", fontsize=9.6, color=MUTED, linespacing=1.42)
    add_card(ax, lx + 2.92, 0.72, 3.04, 0.56, fc=TERRA_LT, ec=TERRA, lw=1.2, radius=0.10, shadow=False, zorder=3)
    ax.text(lx + 4.44, 1.00, "Entanglement = 2.522 nats", ha="center", va="center",
            fontsize=10.2, fontweight="bold", color=TERRA, zorder=4)

    # RIGHT COLUMN: 100-leaf Bottleneck comparison
    rx, rw = 6.94, 6.64
    add_card(ax, rx, 0.48, rw, 5.96, fc=CARD, ec=BORDER, lw=1.8, radius=0.15)
    ax.text(rx + 0.34, 6.08, "At 100 Primes: The Catalan Bottleneck",
            ha="left", va="center", fontsize=14.0, fontweight="bold", color=INK)
    ax.text(rx + 0.34, 5.70, "Root-cut entanglement entropy (in nats) for k = 100 disks",
            ha="left", va="center", fontsize=10.5, color=MUTED)

    bars = [
        ("Naive state-count guess  (2¹⁰⁰ − 2 ≈ 10³⁰ equal-odds channels)", 69.31, "#C5CCD6", INK,
         "69.31 nats  (volume law)"),
        ("100 distinct primes  ·  squarefree √(πk) law", 17.75, TERRA, TERRA,
         "17.75 nats  (74% lower! Grows as √πk)"),
        ("50 twos & 50 threes  ·  fixed prime species", 3.97, BRASS, BRASS,
         "3.97 nats  (caps at 4.64 forever)"),
        ("100 identical 2s  ·  bosonic area law", 2.85, TEAL, TEAL,
         "2.85 nats  (caps at 3.36 forever)"),
    ]

    bar_x0 = rx + 0.34
    max_bar_w = 5.92
    max_val = 72.0
    ys = [4.68, 3.55, 2.48, 1.42]
    bar_h = 0.48

    for (title, val, col, tcol, note), yb in zip(bars, ys):
        ax.text(bar_x0, yb + bar_h + 0.21, title,
                ha="left", va="center", fontsize=9.8, fontweight="bold", color=INK)
        bw = max(0.24, (val / max_val) * max_bar_w)
        rbox = FancyBboxPatch(
            (bar_x0, yb), bw, bar_h,
            boxstyle="round,pad=0,rounding_size=0.08",
            facecolor=col, edgecolor="none", zorder=4
        )
        ax.add_patch(rbox)
        if val > 50:
            ax.text(bar_x0 + bw - 0.16, yb + bar_h / 2.0, note,
                    ha="right", va="center", fontsize=10.0, fontweight="bold", color=INK, zorder=5)
        else:
            ax.text(bar_x0 + bw + 0.16, yb + bar_h / 2.0, note,
                    ha="left", va="center", fontsize=9.6, fontweight="bold", color=tcol, zorder=5)

    # Clean bottom explanation strip inside right panel (ZERO overlap!)
    add_card(ax, rx + 0.34, 0.58, rw - 0.68, 0.68, fc=BRASS_LT, ec=BRASS, lw=1.2,
             radius=0.10, shadow=False, zorder=4)
    ax.text(rx + rw / 2.0, 0.92,
            "Why so low? Even splits (50 vs. 50) carry huge information,\nbut Catalan odds make them rare!",
            ha="center", va="center", fontsize=9.2, fontweight="bold", color=INK, linespacing=1.32, zorder=5)

    fig.savefig(OUT / "02_root_cut_entanglement.png", dpi=300, bbox_inches="tight", pad_inches=0.18)
    plt.close(fig)


# ══════════════════════════════════════════════════════════════════════════════
# VISUAL 3: BRASS HINGES, BUSH COLLAPSE & 8-INCH VS 9-INCH THREAD
# ══════════════════════════════════════════════════════════════════════════════
def make_03_hinges_mobile_string():
    fig, ax = plt.subplots(figsize=(14, 7.6), dpi=300)
    ax.set_xlim(0, 14)
    ax.set_ylim(0, 7.6)
    ax.axis("off")

    ax.text(7.0, 7.22, "Brass Hinges, Bush Collapse & The 8-Inch vs. 9-Inch Thread",
            ha="center", va="center", fontsize=20, fontweight="bold", color=INK)
    ax.text(7.0, 6.80, "Twisting hinges merges four lopsided shapes into one bush — and never changes a single inch of thread length.",
            ha="center", va="center", fontsize=12, color=MUTED)

    # LEFT PANEL: Bush collapse (4 lopsided connected by twists vs 1 balanced via bracket move)
    add_card(ax, 0.42, 0.48, 6.46, 5.98, fc=CARD, ec=BORDER, lw=1.8, radius=0.15)
    ax.text(0.72, 6.12, "A. Twisting Hinges: 5 Trees → 2 Bushes",
            ha="left", va="center", fontsize=12.6, fontweight="bold", color=INK)

    # Lopsided bush container
    add_card(ax, 0.70, 2.94, 5.90, 2.84, fc=TERRA_LT, ec=TERRA, lw=1.6, radius=0.14, shadow=False, zorder=2)
    ax.text(0.92, 5.54, "Lopsided Bush  (4 cards — connected by hinge twists)",
            ha="left", va="center", fontsize=9.8, fontweight="bold", color=TERRA, zorder=3)

    lops_x = [1.44, 2.89, 4.34, 5.79]
    for sid, xc in zip([0, 1, 3, 4], lops_x):
        draw_tree(ax, sid, xc, 4.18, sx=0.54, sy=1.15, root_color=TERRA, edge_color=INK,
                  leaf_r=0.12, fontsize=8, show_hinges=True)

    # Curved twist arrows between them
    for x_a, x_b in [(1.80, 2.52), (3.26, 3.98), (4.70, 5.42)]:
        arr = FancyArrowPatch((x_a, 4.82), (x_b, 4.82),
                              connectionstyle="arc3,rad=-0.42",
                              arrowstyle="<->,head_width=4,head_length=5",
                              color=BRASS, lw=1.8, zorder=7)
        ax.add_patch(arr)
        ax.text((x_a + x_b) / 2.0, 5.14, "twist", ha="center", va="center",
                fontsize=8.5, fontweight="bold", color=BRASS, zorder=8)

    # Bracket move arrow down to Balanced bush
    arr_b = FancyArrowPatch((3.65, 2.92), (3.65, 2.18),
                            arrowstyle="<->,head_width=6,head_length=7",
                            color=TEAL, lw=2.5, zorder=7)
    ax.add_patch(arr_b)
    ax.text(3.84, 2.55, "MUST move a bracket!\n((A×B)×C) ↔ (A×(B×C))",
            ha="left", va="center", fontsize=9.4, fontweight="bold", color=TEAL, zorder=8)

    # Balanced bush container (full width!)
    add_card(ax, 0.70, 0.72, 5.90, 1.44, fc=TEAL_LT, ec=TEAL, lw=1.6, radius=0.14, shadow=False, zorder=2)
    draw_tree(ax, 2, 1.85, 1.40, sx=0.68, sy=0.90, root_color=TEAL, edge_color=INK,
              leaf_r=0.125, fontsize=8, show_hinges=True)
    ax.text(2.86, 1.72, "Balanced Bush  (1 card)", ha="left", va="center",
            fontsize=10.8, fontweight="bold", color=TEAL, zorder=4)
    ax.text(2.86, 1.18, "At 22 leaves: 24.5 billion ordered trees\ncollapse to 1.56 million bushes!",
            ha="left", va="center", fontsize=9.4, color=MUTED, linespacing=1.38, zorder=4)

    # RIGHT PANEL: Measuring the thread (8 inches vs 9 inches)
    add_card(ax, 7.16, 0.48, 6.42, 5.98, fc=CARD, ec=BORDER, lw=1.8, radius=0.15)
    ax.text(7.48, 6.12, "B. Measuring the Thread  (1 inch per edge)",
            ha="left", va="center", fontsize=12.6, fontweight="bold", color=INK)
    ax.text(7.48, 5.74, "Run a separate string from every disk back up to the top hook:",
            ha="left", va="center", fontsize=10.0, color=MUTED)

    # Sub-card 1: Balanced mobile (8 inches)
    add_card(ax, 7.45, 1.74, 2.82, 3.74, fc=TEAL_LT, ec=TEAL, lw=1.6, radius=0.12, shadow=False, zorder=2)
    ax.text(8.86, 5.22, "Balanced Mobile", ha="center", va="center",
            fontsize=11.2, fontweight="bold", color=TEAL, zorder=4)
    # Hook
    ax.plot([8.86, 8.86], [4.96, 4.74], color=BRASS, lw=2.5, zorder=4)
    ax.add_patch(Circle((8.86, 5.00), 0.06, fc="none", ec=BRASS, lw=2.0, zorder=5))
    b_nodes = {"r": (8.86, 4.68), "n1": (8.22, 3.78), "n2": (9.50, 3.78),
               "l0": (7.84, 2.86), "l1": (8.58, 2.86), "l2": (9.14, 2.86), "l3": (9.88, 2.86)}
    for u, v in [("r", "n1"), ("r", "n2"), ("n1", "l0"), ("n1", "l1"), ("n2", "l2"), ("n2", "l3")]:
        ax.plot([b_nodes[u][0], b_nodes[v][0]], [b_nodes[u][1], b_nodes[v][1]],
                color=TEAL, lw=2.4, zorder=4)
    for k in ["r", "n1", "n2"]:
        ax.add_patch(Circle(b_nodes[k], 0.09, fc=BRASS_LT, ec=BRASS, lw=2.0, zorder=6))
    for k, dtxt in zip(["l0", "l1", "l2", "l3"], ["2\"", "2\"", "2\"", "2\""]):
        draw_wood_disk(ax, b_nodes[k][0], b_nodes[k][1], "2", r=0.17, fontsize=10, zorder=7)
        ax.text(b_nodes[k][0], b_nodes[k][1] - 0.35, dtxt, ha="center", va="center",
                fontsize=10.2, fontweight="bold", color=TEAL, zorder=7)
    ax.text(8.86, 2.06, "2 + 2 + 2 + 2 = 8 inches", ha="center", va="center",
            fontsize=10.6, fontweight="bold", color=INK,
            bbox=dict(boxstyle="round,pad=0.22", fc=CARD, ec=TEAL, lw=1.2), zorder=7)

    # Sub-card 2: Lopsided mobile (9 inches)
    add_card(ax, 10.48, 1.74, 2.82, 3.74, fc=TERRA_LT, ec=TERRA, lw=1.6, radius=0.12, shadow=False, zorder=2)
    ax.text(11.89, 5.22, "Lopsided Mobile", ha="center", va="center",
            fontsize=11.2, fontweight="bold", color=TERRA, zorder=4)
    ax.plot([11.89, 11.89], [4.96, 4.74], color=BRASS, lw=2.5, zorder=4)
    ax.add_patch(Circle((11.89, 5.00), 0.06, fc="none", ec=BRASS, lw=2.0, zorder=5))
    l_nodes = {"r": (11.89, 4.68), "l0": (11.05, 3.92), "n1": (12.35, 3.96),
               "l1": (11.78, 3.26), "n2": (12.74, 3.30),
               "l2": (12.38, 2.60), "l3": (13.06, 2.60)}
    for u, v in [("r", "l0"), ("r", "n1"), ("n1", "l1"), ("n1", "n2"), ("n2", "l2"), ("n2", "l3")]:
        ax.plot([l_nodes[u][0], l_nodes[v][0]], [l_nodes[u][1], l_nodes[v][1]],
                color=TERRA, lw=2.4, zorder=4)
    for k in ["r", "n1", "n2"]:
        ax.add_patch(Circle(l_nodes[k], 0.09, fc=BRASS_LT, ec=BRASS, lw=2.0, zorder=6))
    for k, dtxt, dy in [("l0", "1\"", -0.34), ("l1", "2\"", -0.34), ("l2", "3\"", -0.30), ("l3", "3\"", -0.30)]:
        draw_wood_disk(ax, l_nodes[k][0], l_nodes[k][1], "2", r=0.16, fontsize=9.5, zorder=7)
        ax.text(l_nodes[k][0], l_nodes[k][1] + dy, dtxt, ha="center", va="center",
                fontsize=10.2, fontweight="bold", color=TERRA, zorder=7)
    ax.text(11.89, 2.06, "1 + 2 + 3 + 3 = 9 inches", ha="center", va="center",
            fontsize=10.6, fontweight="bold", color=INK,
            bbox=dict(boxstyle="round,pad=0.22", fc=CARD, ec=TERRA, lw=1.2), zorder=7)

    # Bottom theorem strip in right panel (2 clean lines!)
    add_card(ax, 7.45, 0.72, 5.85, 0.82, fc=BRASS_LT, ec=BRASS, lw=1.4, radius=0.12, shadow=False, zorder=3)
    ax.text(10.375, 1.13,
            "Hinge twists never change a single inch of thread\n→ proves a universal 1/√k speed limit on relaxation!",
            ha="center", va="center", fontsize=9.8, fontweight="bold", color=INK, linespacing=1.35, zorder=4)

    fig.savefig(OUT / "03_hinges_mobile_string.png", dpi=300, bbox_inches="tight", pad_inches=0.18)
    plt.close(fig)


# ══════════════════════════════════════════════════════════════════════════════
# VISUAL 4: PRIME CLOCKS & CERTIFIED TRAILS CROSSING RIEMANN'S CRITICAL LINE
# ══════════════════════════════════════════════════════════════════════════════
def make_04_prime_clocks_riemann():
    # Load real Arb certified boxes
    paths = {"s1_Re_gt_1": [], "s1_crit_strip": []}
    with open(DATA / "arb_covers.csv") as f:
        for row in csv.DictReader(f):
            g = row["germ"]
            if g in paths:
                x_mid = 0.5 * (float(row["left"]) + float(row["right"]))
                y_mid = float(row["center_y"])
                paths[g].append((x_mid, y_mid))

    fig = plt.figure(figsize=(14, 7.2), dpi=300)
    fig.patch.set_facecolor(BG)

    fig.suptitle("Prime Clocks & Certified Trails Across Riemann's Critical Line",
                 fontsize=20, fontweight="bold", color=INK, y=0.965)
    fig.text(0.5, 0.91,
             "Each prime contributes a spinning arrow p⁻ˢ. Follow where the chain hits the Catalan fold P(s) = 1/4 → ∞.",
             ha="center", va="center", fontsize=12, color=MUTED)

    # Left axes: Prime clock chain illustration
    ax1 = fig.add_axes([0.055, 0.12, 0.40, 0.72])
    ax1.set_facecolor(CARD)
    for sp in ax1.spines.values():
        sp.set_color(BORDER)
        sp.set_linewidth(1.4)

    # Compute real head-to-tail partial sums of prime arrows at s = 1.5443 + 10.0154i
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    s_ex = complex(1.5443, 10.0154)
    pts = [0j]
    for p in primes:
        pts.append(pts[-1] + p ** (-s_ex))

    xs = [z.real for z in pts]
    ys = [z.imag for z in pts]

    # Subtle target crosshairs at 1/4
    ax1.axhline(0, color=BORDER, lw=1.0, zorder=1)
    ax1.axvline(0.25, color=BRASS, ls=":", lw=1.2, alpha=0.8, zorder=1)

    # Draw arrows
    colors_p = [TEAL, TERRA, BRASS, BERRY, "#5C6BC0"]
    for i in range(len(primes)):
        col = colors_p[i % len(colors_p)] if i < 5 else MUTED
        lw = 2.6 if i < 4 else 1.5
        ax1.annotate("", xy=(xs[i + 1], ys[i + 1]), xytext=(xs[i], ys[i]),
                     arrowprops=dict(arrowstyle="-|>,head_width=0.22,head_length=0.35",
                                     color=col, lw=lw, shrinkA=0, shrinkB=0),
                     zorder=5 if i < 4 else 3)
        if i < 4:
            mx = 0.5 * (xs[i] + xs[i + 1])
            my = 0.5 * (ys[i] + ys[i + 1])
            ox, oy = [(0.025, 0.022), (-0.065, -0.025), (0.02, -0.032), (-0.045, 0.025)][i]
            ax1.text(mx + ox, my + oy, f"p = {primes[i]}", fontsize=10, fontweight="bold",
                     color=col, zorder=7)

    # Origin dot
    ax1.scatter([0], [0], s=55, color=INK, zorder=7)
    ax1.text(-0.01, -0.04, "0", fontsize=10, fontweight="bold", color=INK, ha="right")

    # Target bullseye at P(s) = 1/4
    ax1.scatter([0.25], [0.0], s=180, fc=BRASS_LT, ec=BRASS, lw=2.4, zorder=8)
    ax1.scatter([0.25], [0.0], s=40, fc=BRASS, ec="none", zorder=9)
    ax1.annotate("Catalan fold target\nP(s) = 1/4  (then → +∞)",
                 xy=(0.25, 0.0), xytext=(0.14, 0.145),
                 fontsize=10.2, fontweight="bold", color=INK,
                 bbox=dict(boxstyle="round,pad=0.32", fc=BRASS_LT, ec=BRASS, lw=1.3),
                 arrowprops=dict(arrowstyle="->", color=BRASS, lw=1.6),
                 zorder=9)

    ax1.set_title("A. Spinning Prime Arrows at s = 1.544 + 10.015 i",
                  fontsize=12.5, fontweight="bold", color=INK, pad=10)
    ax1.set_xlabel("Real part of prime sum  Re P(s)", fontsize=10.5)
    ax1.set_ylabel("Imaginary part  Im P(s)", fontsize=10.5)
    ax1.set_xlim(-0.08, 0.44)
    ax1.set_ylim(-0.34, 0.24)
    ax1.grid(True, color="#EFEAE1", lw=0.8)

    # Right axes: Real Arb-certified paths in complex s-plane
    ax2 = fig.add_axes([0.525, 0.12, 0.435, 0.72])
    ax2.set_facecolor(CARD)
    for sp in ax2.spines.values():
        sp.set_color(BORDER)
        sp.set_linewidth(1.4)

    # Shaded regions
    ax2.axvspan(1.0, 1.72, color=BRASS_LT, alpha=0.45, zorder=0)
    ax2.text(1.36, 6.22, "Ordinary prime sum\nconverges  (Re s > 1)",
             ha="center", va="center", fontsize=9.2, color=BRASS, fontweight="bold")

    # Critical line Re s = 1/2
    ax2.axvline(0.5, color=BERRY, ls="--", lw=2.2, zorder=2)
    ax2.text(0.525, 11.42, "Riemann Critical Line\nRe s = 1/2  (no finite endpoints!)",
             ha="left", va="top", fontsize=9.5, fontweight="bold", color=BERRY)

    # Half-zero line Re s = 1/4
    ax2.axvline(0.25, color=TEAL, ls=":", lw=1.6, alpha=0.85, zorder=2)
    ax2.text(0.23, 6.22, "Re s = 1/4\n(half-zeros)", ha="right", va="center",
             fontsize=9.0, color=TEAL, fontweight="bold")

    # Plot both Arb certified paths
    for germ, start_lbl, zname, start_xy, end_off in [
        ("s1_crit_strip", "Start fold\n(0.754 + 7.767 i)",
         "ρ₁ / 2 ≈ 0.25 + 7.067 i", (1.03, 7.82), (0.04, -0.55)),
        ("s1_Re_gt_1", "Start fold\n(1.544 + 10.012 i)",
         "ρ₂ / 2 ≈ 0.25 + 10.511 i", (1.18, 9.48), (0.05, 0.42)),
    ]:
        arr = np.array(paths[germ])
        ax2.plot(arr[:, 0], arr[:, 1], color=TEAL, lw=3.2, solid_capstyle="round", zorder=5)
        sx0, sy0 = arr[-1]
        ex0, ey0 = arr[0]
        ax2.scatter([sx0], [sy0], s=85, fc=BRASS, ec=INK, lw=1.2, zorder=7)
        ax2.scatter([ex0], [ey0], s=110, marker="D", fc=BERRY, ec=CARD, lw=1.3, zorder=8)

        ax2.annotate(start_lbl,
                     xy=(sx0, sy0), xytext=start_xy,
                     fontsize=8.8, color=INK,
                     bbox=dict(boxstyle="round,pad=0.24", fc=BRASS_LT, ec=BRASS, lw=1.0),
                     arrowprops=dict(arrowstyle="->", color=BRASS, lw=1.3), zorder=9)
        ax2.annotate(zname,
                     xy=(ex0, ey0), xytext=(ex0 + end_off[0], ey0 + end_off[1]),
                     fontsize=9.5, fontweight="bold", color=BERRY,
                     bbox=dict(boxstyle="round,pad=0.25", fc=BERRY_LT, ec=BERRY, lw=1.1),
                     arrowprops=dict(arrowstyle="->", color=BERRY, lw=1.4), zorder=9)

    # Label box counts neatly along trails
    ax2.text(0.84, 9.88, "381 Arb boxes\n(certified!)", fontsize=9.0, fontweight="bold",
             color=TEAL, ha="center", bbox=dict(boxstyle="round,pad=0.22", fc=TEAL_LT, ec=TEAL, lw=1.0))
    ax2.text(0.96, 7.05, "1,388 Arb boxes\n(certified!)", fontsize=9.0, fontweight="bold",
             color=TEAL, ha="center", bbox=dict(boxstyle="round,pad=0.22", fc=TEAL_LT, ec=TEAL, lw=1.0))

    # Formula callout explaining the minus sign (placed cleanly in open space!)
    ax2.text(1.14, 8.78,
             "Why HALF a zeta zero?\nP(s) = log ζ(s) − ½ log ζ(2s) + …\nThe minus sign flips the plunge\nat ζ(2s) = 0 into +∞!",
             ha="center", va="center", fontsize=8.8, color=INK,
             bbox=dict(boxstyle="round,pad=0.34", fc=CARD, ec=INK, lw=1.1), zorder=9)

    ax2.set_title("B. Two Arb-Certified Trails Ending at Half-Zeros",
                  fontsize=12.5, fontweight="bold", color=INK, pad=10)
    ax2.set_xlabel("Real part  Re s", fontsize=10.5)
    ax2.set_ylabel("Imaginary part  Im s", fontsize=10.5)
    ax2.set_xlim(0.05, 1.70)
    ax2.set_ylim(5.85, 11.65)
    ax2.grid(True, color="#EFEAE1", lw=0.8)

    fig.savefig(OUT / "04_prime_clocks_riemann.png", dpi=300, bbox_inches="tight", pad_inches=0.18)
    plt.close(fig)


# ══════════════════════════════════════════════════════════════════════════════
# VISUAL 5: UNIVERSAL AIRY COLLAPSE + 52.89° COMPLEX SPLIT
# ══════════════════════════════════════════════════════════════════════════════
def make_05_airy_unification_53deg():
    airy_data = json.loads((DATA / "airy.json").read_text())
    pts = airy_data["collapse"]
    X = np.array([p["X"] for p in pts])
    U_airy = np.array([p["U_airy"] for p in pts])
    U_red = np.array([p["U_redshift"] for p in pts])
    U_loop = np.array([p["U_loop"] for p in pts])

    # Smooth Airy curve via exact Maclaurin series (machine precision on [-2.3, 2.1])
    xs_smooth = np.linspace(-2.18, 2.0, 400)
    c1 = 1.0 / (3.0 ** (2.0 / 3.0) * math.gamma(2.0 / 3.0))
    c2 = 1.0 / (3.0 ** (1.0 / 3.0) * math.gamma(1.0 / 3.0))
    f = np.ones_like(xs_smooth)
    g = xs_smooth.copy()
    fp = np.zeros_like(xs_smooth)
    gp = np.ones_like(xs_smooth)
    term_f = np.ones_like(xs_smooth)
    term_g = xs_smooth.copy()
    for n in range(1, 35):
        term_f = term_f * (xs_smooth ** 3) / ((3 * n - 1) * (3 * n))
        term_g = term_g * (xs_smooth ** 3) / ((3 * n) * (3 * n + 1))
        f += term_f
        g += term_g
        fp += (3 * n) * term_f / np.where(xs_smooth != 0, xs_smooth, 1.0)
        gp += (3 * n + 1) * term_g / np.where(xs_smooth != 0, xs_smooth, 1.0)
    # Fix x=0 exact derivatives
    fp = np.where(xs_smooth == 0, 0.0, fp)
    gp = np.where(xs_smooth == 0, 1.0, gp)
    ai = c1 * f - c2 * g
    aip = c1 * fp - c2 * gp
    U_smooth = -aip / ai

    fig = plt.figure(figsize=(14, 7.0), dpi=300)
    fig.patch.set_facecolor(BG)
    fig.suptitle("Two Different Worlds, One Universal Airy Curve — Then a 53° Split",
                 fontsize=20, fontweight="bold", color=INK, y=0.965)
    fig.text(0.5, 0.91,
             "Feynman loops (poles) and string-redshift (smooth steep walls) match identically on ℝ, then diverge sharply in ℂ.",
             ha="center", va="center", fontsize=12, color=MUTED)

    # Left panel: Real-axis Airy collapse
    ax1 = fig.add_axes([0.06, 0.13, 0.43, 0.70])
    ax1.set_facecolor(CARD)
    for sp in ax1.spines.values():
        sp.set_color(BORDER)
        sp.set_linewidth(1.4)

    a1 = -2.33810741
    ax1.axvline(a1, color=BERRY, ls="--", lw=2.0, zorder=2)
    ax1.annotate("First Airy zero\na₁ ≈ −2.338\n(blowup wall)",
                 xy=(a1, -2.55), xytext=(-1.72, -2.85),
                 ha="left", va="center", fontsize=9.0, fontweight="bold", color=BERRY,
                 bbox=dict(boxstyle="round,pad=0.26", fc=BERRY_LT, ec=BERRY, lw=1.0),
                 arrowprops=dict(arrowstyle="->", color=BERRY, lw=1.4), zorder=8)

    ax1.plot(xs_smooth, U_smooth, color=INK, lw=2.8, label="Universal Airy profile  −Ai'(X)/Ai(X)", zorder=4)
    ax1.scatter(X, U_loop, s=68, fc=TEAL, ec=CARD, lw=1.0, marker="o",
                label="Feynman loop model  Z_N  (N = 200)", zorder=6)
    ax1.scatter(X, U_red, s=68, fc=TERRA, ec=CARD, lw=0.9, marker="^",
                label="String-price model  G(s, z)  (z = 10⁻⁴)", zorder=7)

    ax1.axvline(0.0, color=BRASS, ls=":", lw=1.3, zorder=1)
    ax1.annotate("Catalan fold X = 0\nBoth hit −Ai'(0)/Ai(0) ≈ +0.729",
                 xy=(0.0, 0.729), xytext=(0.30, -1.05),
                 fontsize=9.5, fontweight="bold", color=INK,
                 bbox=dict(boxstyle="round,pad=0.30", fc=BRASS_LT, ec=BRASS, lw=1.2),
                 arrowprops=dict(arrowstyle="->", color=BRASS, lw=1.6), zorder=8)

    ax1.set_title("A. Same Leading Law at the Real Fold", fontsize=13, fontweight="bold", color=INK, pad=10)
    ax1.set_xlabel("Rescaled distance from the fold  X", fontsize=10.5)
    ax1.set_ylabel("Rescaled response  −(G − 1/2) / scale", fontsize=10.5)
    ax1.set_xlim(-2.55, 2.05)
    ax1.set_ylim(-4.0, 2.0)
    ax1.grid(True, color="#EFEAE1", lw=0.8)
    ax1.legend(loc="lower right", frameon=True, facecolor=CARD, edgecolor=BORDER, fontsize=9.5)

    # Right panel: Complex 52.89° geometric split around s0 = s1_crit
    ax2 = fig.add_axes([0.545, 0.13, 0.41, 0.70])
    ax2.set_facecolor(CARD)
    for sp in ax2.spines.values():
        sp.set_color(BORDER)
        sp.set_linewidth(1.4)

    # Exact q_crit from constants.json
    q_re, q_im = 0.053815872431242566, -0.28557228452489713
    phi = math.atan2(q_im, q_re)  # ~ -79.33 deg
    ang_lag = math.pi - phi       # ~ 259.33 deg (or -100.67 deg)
    ang_red = math.pi - phi / 3.0 # ~ 206.44 deg (or -153.56 deg)
    # Convert to degrees in [0, 360)
    deg_lag = math.degrees(ang_lag) % 360.0
    deg_red = math.degrees(ang_red) % 360.0
    sep_deg = abs(deg_lag - deg_red)  # 52.89 deg!

    # Draw subtle concentric compass rings
    for r in [0.35, 0.70, 1.05]:
        ax2.add_patch(Circle((0, 0), r, fc="none", ec="#EAE3D8", lw=1.0, ls="--", zorder=1))
    ax2.axhline(0, color="#E4DDD2", lw=1.0, zorder=1)
    ax2.axvline(0, color="#E4DDD2", lw=1.0, zorder=1)

    # Shaded angle wedge between the two rays
    w = Wedge((0, 0), 0.78, min(deg_red, deg_lag), max(deg_red, deg_lag),
              facecolor=BRASS_LT, edgecolor=BRASS, lw=1.6, alpha=0.85, zorder=2)
    ax2.add_patch(w)

    # Draw rays
    L = 1.12
    x_lag, y_lag = L * math.cos(ang_lag), L * math.sin(ang_lag)
    x_red, y_red = L * math.cos(ang_red), L * math.sin(ang_red)

    ax2.annotate("", xy=(x_lag, y_lag), xytext=(0, 0),
                 arrowprops=dict(arrowstyle="-|>,head_width=0.32,head_length=0.45",
                                 color=BERRY, lw=3.2), zorder=6)
    ax2.annotate("", xy=(x_red, y_red), xytext=(0, 0),
                 arrowprops=dict(arrowstyle="-|>,head_width=0.32,head_length=0.45",
                                 color=TERRA, lw=3.2), zorder=6)

    # Center fold point
    ax2.scatter([0], [0], s=140, fc=BRASS, ec=INK, lw=1.6, zorder=8)
    ax2.text(0.10, 0.14, "Complex fold s₀\n(0.754 + 7.767 i)",
             ha="left", va="bottom", fontsize=10, fontweight="bold", color=INK,
             bbox=dict(boxstyle="round,pad=0.25", fc=CARD, ec=BRASS, lw=1.1), zorder=9)

    # Angle label inside wedge
    mid_ang = math.radians(0.5 * (deg_red + deg_lag))
    ax2.text(0.52 * math.cos(mid_ang) - 0.02, 0.52 * math.sin(mid_ang),
             f"{sep_deg:.2f}°", ha="center", va="center",
             fontsize=14, fontweight="bold", color=INK, zorder=9)

    # Ray annotations
    ax2.text(x_red - 0.14, y_red + 0.56,
             "String-price escape\n(G = 2 steep wall)\nangle = π − φ/3",
             ha="left", va="bottom", fontsize=9.4, fontweight="bold", color=TERRA,
             bbox=dict(boxstyle="round,pad=0.28", fc=TERRA_LT, ec=TERRA, lw=1.2), zorder=9)
    ax2.text(x_lag + 0.12, y_lag + 0.12,
             "First Laguerre loop pole\nangle = π − φ",
             ha="left", va="center", fontsize=9.8, fontweight="bold", color=BERRY,
             bbox=dict(boxstyle="round,pad=0.28", fc=BERRY_LT, ec=BERRY, lw=1.2), zorder=9)

    # Explanation pill at top
    ax2.text(0.0, 1.05,
             "Why the 53° split?  Cube-root scaling (q₀ z)¹/³\ndivides the complex phase φ by 3!",
             ha="center", va="center", fontsize=9.8, fontweight="bold", color=INK,
             bbox=dict(boxstyle="round,pad=0.32", fc=TEAL_LT, ec=TEAL, lw=1.2), zorder=9)

    ax2.set_title("B. Diverging Directions Around the Complex Fold", fontsize=13, fontweight="bold", color=INK, pad=10)
    ax2.set_xlabel("Δ Re s  (local direction)", fontsize=10.5)
    ax2.set_ylabel("Δ Im s  (local direction)", fontsize=10.5)
    ax2.set_xlim(-1.32, 1.18)
    ax2.set_ylim(-1.32, 1.32)
    ax2.set_aspect("equal")

    fig.savefig(OUT / "05_airy_unification_53deg.png", dpi=300, bbox_inches="tight", pad_inches=0.18)
    plt.close(fig)


# ══════════════════════════════════════════════════════════════════════════════
# VISUAL 6: SETTING z = 2 TURNS THE CROOKED BET FAIR!
# ══════════════════════════════════════════════════════════════════════════════
def make_06_fair_bet_payoff():
    fig, ax = plt.subplots(figsize=(14, 6.2), dpi=300)
    ax.set_xlim(0, 14)
    ax.set_ylim(0, 6.2)
    ax.axis("off")

    ax.text(7.0, 5.80, "Paying for String (z = 2) Turns the Crooked Bet Fair",
            ha="center", va="center", fontsize=21, fontweight="bold", color=INK)
    ax.text(7.0, 5.38, "Each extra inch carrying a 2 multiplies a card's statistical weight by 2⁻² = 1/4 — balancing the entire deck.",
            ha="center", va="center", fontsize=12, color=MUTED)

    # LEFT BOX: Before (z = 0)
    add_card(ax, 0.45, 0.55, 5.10, 4.45, fc=CARD, ec=TERRA, lw=2.0, radius=0.15)
    ax.text(3.00, 4.65, "BEFORE: Free String  (z = 0)", ha="center", va="center",
            fontsize=13.5, fontweight="bold", color=TERRA)
    ax.text(3.00, 4.26, "4 lopsided cards (9 in)  vs.  1 balanced card (8 in)",
            ha="center", va="center", fontsize=10.3, color=MUTED)

    # 4 mini terracotta cards + 1 mini teal card
    for i in range(4):
        cx = 0.78 + i * 0.84
        add_card(ax, cx, 2.38, 0.72, 1.38, fc=TERRA_LT, ec=TERRA, lw=1.4, radius=0.08, shadow=False, zorder=3)
        ax.text(cx + 0.36, 3.44, "2×8", ha="center", va="center", fontsize=8.5, fontweight="bold", color=TERRA, zorder=4)
        ax.text(cx + 0.36, 2.98, "9 in", ha="center", va="center", fontsize=9.5, fontweight="bold", color=INK, zorder=4)
        ax.text(cx + 0.36, 2.60, "wt 1", ha="center", va="center", fontsize=8.5, color=MUTED, zorder=4)

    ax.text(4.25, 3.07, "vs", ha="center", va="center", fontsize=11, fontweight="bold", color=MUTED)
    add_card(ax, 4.50, 2.38, 0.78, 1.38, fc=TEAL_LT, ec=TEAL, lw=1.6, radius=0.08, shadow=False, zorder=3)
    ax.text(4.89, 3.44, "4×4", ha="center", va="center", fontsize=8.5, fontweight="bold", color=TEAL, zorder=4)
    ax.text(4.89, 2.98, "8 in", ha="center", va="center", fontsize=9.5, fontweight="bold", color=INK, zorder=4)
    ax.text(4.89, 2.60, "wt 1", ha="center", va="center", fontsize=8.5, color=MUTED, zorder=4)

    # Odds bar
    add_card(ax, 0.78, 1.15, 3.55, 0.62, fc=TERRA, ec="none", lw=0, radius=0.10, shadow=False, zorder=3)
    ax.text(2.555, 1.46, "Me: 80%  (4 cards)", ha="center", va="center",
            fontsize=11, fontweight="bold", color=CARD, zorder=4)
    add_card(ax, 4.42, 1.15, 0.88, 0.62, fc=TEAL, ec="none", lw=0, radius=0.10, shadow=False, zorder=3)
    ax.text(4.86, 1.46, "20%", ha="center", va="center",
            fontsize=10.5, fontweight="bold", color=CARD, zorder=4)
    ax.text(3.00, 0.82, "Crooked 4-to-1 odds", ha="center", va="center",
            fontsize=10.5, fontweight="bold", color=TERRA)

    # CENTER TRANSFORMATION ARROW
    add_card(ax, 5.82, 2.02, 2.36, 1.78, fc=BRASS_LT, ec=BRASS, lw=1.8, radius=0.14)
    ax.text(7.00, 3.44, "Set string price", ha="center", va="center",
            fontsize=10.5, fontweight="bold", color=BRASS)
    ax.text(7.00, 3.00, "z = 2", ha="center", va="center",
            fontsize=20, fontweight="bold", color=INK)
    ax.text(7.00, 2.42, "1 inch shorter\n= 2² = 4× weight!", ha="center", va="center",
            fontsize=10.0, fontweight="bold", color=INK, linespacing=1.3)
    ax.annotate("", xy=(8.42, 2.91), xytext=(8.18, 2.91),
                arrowprops=dict(arrowstyle="-|>,head_width=0.45,head_length=0.55", color=BRASS, lw=3.0))
    ax.annotate("", xy=(5.82, 2.91), xytext=(5.58, 2.91),
                arrowprops=dict(arrowstyle="-|>,head_width=0.45,head_length=0.55", color=BRASS, lw=3.0))

    # RIGHT BOX: After (z = 2)
    add_card(ax, 8.45, 0.55, 5.10, 4.45, fc=CARD, ec=TEAL, lw=2.0, radius=0.15)
    ax.text(11.00, 4.65, "AFTER: String Priced at z = 2", ha="center", va="center",
            fontsize=13.5, fontweight="bold", color=TEAL)
    ax.text(11.00, 4.26, "4 lopsided cards  vs.  4 copies of the 4×4 card!",
            ha="center", va="center", fontsize=10.3, color=MUTED)

    # 4 mini terracotta + 4 mini teal cards
    for i in range(4):
        cx = 8.70 + i * 0.54
        add_card(ax, cx, 2.42, 0.46, 1.32, fc=TERRA_LT, ec=TERRA, lw=1.3, radius=0.07, shadow=False, zorder=3)
        ax.text(cx + 0.23, 3.30, "2×8", ha="center", va="center", fontsize=7.5, fontweight="bold", color=TERRA, zorder=4)
        ax.text(cx + 0.23, 2.84, "9\"", ha="center", va="center", fontsize=8.5, fontweight="bold", color=INK, zorder=4)

    ax.text(11.00, 3.08, "=", ha="center", va="center", fontsize=18, fontweight="bold", color=BRASS)

    for i in range(4):
        cx = 11.24 + i * 0.54
        add_card(ax, cx, 2.42, 0.46, 1.32, fc=TEAL_LT, ec=TEAL, lw=1.4, radius=0.07, shadow=False, zorder=3)
        ax.text(cx + 0.23, 3.30, "4×4", ha="center", va="center", fontsize=7.5, fontweight="bold", color=TEAL, zorder=4)
        ax.text(cx + 0.23, 2.84, "8\"", ha="center", va="center", fontsize=8.5, fontweight="bold", color=INK, zorder=4)

    # Fair 50/50 bar
    add_card(ax, 8.78, 1.15, 2.18, 0.62, fc=TERRA, ec="none", lw=0, radius=0.10, shadow=False, zorder=3)
    ax.text(9.87, 1.46, "Me: 50%  (4)", ha="center", va="center",
            fontsize=11, fontweight="bold", color=CARD, zorder=4)
    add_card(ax, 11.06, 1.15, 2.18, 0.62, fc=TEAL, ec="none", lw=0, radius=0.10, shadow=False, zorder=3)
    ax.text(12.15, 1.46, "You: 50%  (4)", ha="center", va="center",
            fontsize=11, fontweight="bold", color=CARD, zorder=4)
    ax.text(11.00, 0.82, "Exact 4-to-4 FAIR BET!", ha="center", va="center",
            fontsize=11, fontweight="bold", color=TEAL)

    fig.savefig(OUT / "06_fair_bet_payoff.png", dpi=300, bbox_inches="tight", pad_inches=0.18)
    plt.close(fig)


# ══════════════════════════════════════════════════════════════════════════════
# VISUAL 7: WHY THIS DISCOVERY MATTERS (ONE FOLD, FOUR WORLDS)
# ══════════════════════════════════════════════════════════════════════════════
def make_07_why_it_matters_map():
    fig, ax = plt.subplots(figsize=(14, 8.0), dpi=300)
    ax.set_xlim(0, 14)
    ax.set_ylim(0, 8.0)
    ax.axis("off")

    ax.text(7.0, 7.60, "Why This Discovery Matters: One Catalan Fold Unifies Four Worlds",
            ha="center", va="center", fontsize=20, fontweight="bold", color=INK)
    ax.text(7.0, 7.18, "Keeping the assembly history that ordinary arithmetic erases turns the integers into a live physics laboratory.",
            ha="center", va="center", fontsize=12, color=MUTED)

    # Four corner cards
    cards = [
        (0.30, 4.18, 5.18, 2.58, TEAL, TEAL_LT, "1 · QUANTUM INFORMATION",
         "State-Counting Lies About Entanglement",
         "• Identical primes obey an exact area law (≤ 3.36 nats).\n"
         "• Distinct primes hit exact square-root criticality √(πk)\n"
         "  even with 2ᵏ − 2 Schmidt channels!\n"
         "• Same geometry — species alone flips the scaling law."),
        (8.52, 4.18, 5.18, 2.58, BRASS, BRASS_LT, "2 · QUANTUM DYNAMICS",
         "Symmetry Collapse & Speed Limit",
         "• Fast hinge twists collapse 24.5B trees → 1.56M bushes\n"
         "  while preserving the spectral gap up to constants.\n"
         "• Thread length proves an exact 1/√k gap ceiling\n"
         "  for every positive twist rate (z_dyn ∈ [1/2, 1])."),
        (0.30, 1.18, 5.18, 2.58, BERRY, BERRY_LT, "3 · NUMBER THEORY",
         "Bridge Across Riemann's Critical Line",
         "• Analytic continuation of the prime-tree branch cut\n"
         "  sweeps directly across Re s = 1/2.\n"
         "• 1,769 Arb interval boxes rigorously certify trails\n"
         "  ending at half the first two zeta zeros: ρ₁/2 and ρ₂/2."),
        (8.52, 1.18, 5.18, 2.58, TERRA, TERRA_LT, "4 · UNIVERSAL CRITICALITY",
         "Airy Universality + 53° Complex Split",
         "• Feynman loops (poles) and depth-redshift strings\n"
         "  (smooth walls) share the exact Airy curve Ai'/Ai.\n"
         "• Beyond leading order they separate cleanly — and in ℂ\n"
         "  their escape rays diverge by 52.89° = (2/3) arg(q₀)."),
    ]

    # Spokes from center (7.0, 3.98) to each card inner corner
    hub_x, hub_y = 7.0, 3.98
    spoke_targets = [(5.48, 5.08), (8.52, 5.08), (5.48, 2.88), (8.52, 2.88)]
    spoke_cols = [TEAL, BRASS, BERRY, TERRA]
    for (tx, ty), col in zip(spoke_targets, spoke_cols):
        ax.plot([hub_x, tx], [hub_y, ty], color=col, lw=3.0, zorder=2)

    for x, y, w, h, col, tint, tag, title, body in cards:
        add_card(ax, x, y, w, h, fc=CARD, ec=col, lw=2.0, radius=0.15, zorder=3)
        add_card(ax, x + 0.22, y + h - 0.46, 2.75, 0.30, fc=tint, ec=col, lw=1.0,
                 radius=0.08, shadow=False, zorder=4)
        ax.text(x + 0.34, y + h - 0.31, tag, ha="left", va="center",
                fontsize=8.6, fontweight="bold", color=col, zorder=5)
        ax.text(x + 0.22, y + h - 0.78, title, ha="left", va="center",
                fontsize=11.0, fontweight="bold", color=INK, zorder=5)
        ax.text(x + 0.22, y + 0.22, body, ha="left", va="bottom",
                fontsize=9.0, color=MUTED, linespacing=1.42, zorder=5)

    # Center medallion (sleek size with breathing room!)
    c_outer = Circle((hub_x, hub_y), 1.22, facecolor=INK, edgecolor=BRASS, linewidth=3.4, zorder=6)
    ax.add_patch(c_outer)
    c_inner = Circle((hub_x, hub_y), 1.10, facecolor="none", edgecolor=BRASS, linewidth=1.0, ls="--", zorder=7)
    ax.add_patch(c_inner)
    ax.text(hub_x, hub_y + 0.50, "THE CATALAN FOLD", ha="center", va="center",
            fontsize=8.6, fontweight="bold", color=BRASS_LT, zorder=8)
    ax.text(hub_x, hub_y + 0.05, "Z = P + Z²", ha="center", va="center",
            fontsize=18.5, fontweight="bold", color=CARD, zorder=8)
    ax.text(hub_x, hub_y - 0.38, "pinches at  P = 1/4", ha="center", va="center",
            fontsize=10.0, fontweight="bold", color="#F3D48B", zorder=8)
    ax.text(hub_x, hub_y - 0.72, "(prime-leaf tree gas)", ha="center", va="center",
            fontsize=8.4, color="#C9D0DA", zorder=8)

    # Bottom verification ribbon
    add_card(ax, 0.30, 0.25, 13.40, 0.62, fc=INK, ec=BRASS, lw=1.6, radius=0.14, shadow=False, zorder=4)
    ax.text(7.0, 0.56,
            "VERIFIED SCIENCE:  254 Zero-Sorry Lean 4 Theorems  ·  1,769 Arb Interval Boxes  ·  54 Exact Rational Schur Gaps (10⁻³⁵)  ·  Open Source",
            ha="center", va="center", fontsize=9.2, fontweight="bold", color=BRASS_LT, zorder=5)

    fig.savefig(OUT / "07_why_it_matters_map.png", dpi=300, bbox_inches="tight", pad_inches=0.18)
    plt.close(fig)


if __name__ == "__main__":
    make_01_five_card_bet()
    make_02_root_cut_entanglement()
    make_03_hinges_mobile_string()
    make_04_prime_clocks_riemann()
    make_05_airy_unification_53deg()
    make_06_fair_bet_payoff()
    make_07_why_it_matters_map()
    print("Generated 7 custom blog visuals in", OUT)

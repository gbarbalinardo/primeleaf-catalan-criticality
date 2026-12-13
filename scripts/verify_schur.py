"""Reconstruct all 54 gap certificates independently of the original witnesses.

SciPy proposes columns and eigenvectors. Integer products, rational congruences
and exact residuals about the archived centers determine acceptance.
"""
import csv
import math
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import LinearOperator, cg, eigsh

TABLE = Path(__file__).resolve().parents[1] / "data" / "schur_certificates.csv"
TOL = Fraction(1, 10**35)


@lru_cache(None)
def trees(k):
    if k == 1:
        return (0,)
    return tuple((a, b) for j in range(1, k) for a in trees(j) for b in trees(k-j))


def mirror(t):
    return (mirror(t[1]), mirror(t[0])) if t else 0


def neighbors(t, swap):
    if t:
        a, b = t
        if swap:
            if a != b:
                yield b, a
        else:
            if a:
                yield a[0], (a[1], b)
            if b:
                yield (a, b[0]), b[1]
        for c in neighbors(a, swap):
            yield c, b
        for c in neighbors(b, swap):
            yield a, c


def laplacian(index, swap):
    rowptr, cols = [0], []
    for tree in index:
        cols.extend(index[u] for u in neighbors(tree, swap))
        rowptr.append(len(cols))
    n = len(index)
    edges = sp.csr_matrix((np.ones(len(cols), dtype=np.int64), cols, rowptr), shape=(n, n))
    lap = sp.diags(np.diff(rowptr), dtype=np.int64, format="csr") - edges
    assert (lap-lap.T).nnz == 0 and np.all(lap @ np.ones(n) == 0)
    return lap


def polygon_rotation(index, k):
    def diagonals(t):
        chords = []

        def visit(tree, start):
            if not tree:
                return start+1
            end = visit(tree[1], visit(tree[0], start))
            chords.append((start, end))
            return end

        assert visit(t, 0) == k
        return frozenset(chords[:-1])

    labels = {diagonals(t): i for t, i in index.items()}
    perm = np.array([labels[frozenset(tuple(sorted(((a+1)%(k+1), (b+1)%(k+1))))
                                      for a, b in chords)] for chords in labels])
    assert np.array_equal(np.sort(perm), np.arange(len(index)))
    return perm


def positive_count(matrix):
    """A partial rational LDL elimination suffices for a lower bound."""
    count = 0
    while matrix:
        i = next((j for j, row in enumerate(matrix) if row[j]), None)
        if i is None:
            break
        d = matrix[i][i]
        count += d > 0
        keep = [j for j in range(len(matrix)) if j != i]
        matrix = [[matrix[a][b]-matrix[a][i]*matrix[i][b]/d for b in keep] for a in keep]
    return count


def schur(C, k, threshold, previous):
    """C = 10 H. Remove block means to bound the Schur error in thousandths."""
    n = C.shape[0]
    A = 100*C - threshold*sp.eye(n, format="csr", dtype=np.int64)
    sizes = np.array([len(trees(j))*len(trees(k-j)) for j in range(1, k)])
    blocks = np.repeat(np.arange(k-1), sizes)
    assert n == sizes.sum() and previous > threshold

    def means(x):
        return (np.bincount(blocks, x)/sizes)[blocks]

    def op(x):
        p = means(x)
        y = A @ (x-p)
        return y - means(y) + 1000*p

    operator = LinearOperator((n, n), matvec=op, dtype=float)
    columns = []
    for j, size in enumerate(sizes):
        v = (blocks == j)/math.sqrt(size)
        av = A @ v
        u, flag = cg(operator, means(av)-av, rtol=1e-9, atol=0)
        assert flag == 0
        columns.append(np.rint(1e6*(v+u-means(u))).astype(np.int64))
    Y = np.column_stack(columns)
    # Guard each fixed-width product by an upper bound on absolute sums.
    ymax = int(np.abs(Y).max())
    assert A.dtype == np.int64 and ymax < 10**8
    assert int(max(np.diff(A.indptr)))*int(abs(A).max())*ymax < 2**62
    R = A @ Y
    assert n*int(abs(R).max()) < 2**62
    assert int(abs(R).sum(axis=0).max())*ymax < 2**62
    gram = Y.T @ R
    assert np.array_equal(gram, gram.T)
    error = 0
    for block in np.split(R, np.cumsum(sizes)[:-1]):
        z = block-block.sum(axis=0)//len(block)
        assert z.size*int(abs(z).max())**2 < 2**62
        error += int((z*z).sum())
    shift = Fraction(error, previous-threshold)
    return positive_count([[Fraction(int(g)) - (shift if i == j else 0)
                            for j, g in enumerate(row)] for i, row in enumerate(gram)])


def witness(C, perm, sign, center):
    """Refine one parity witness using a deflated solve. Test against center exactly."""
    n = len(perm)
    left = np.flatnonzero(perm >= np.arange(n) if sign == 1 else perm > np.arange(n))
    right = perm[left]
    m = len(left)
    U = sp.csr_matrix((np.r_[np.ones(m), np.full(m, sign)],
                       (np.r_[left, right], np.tile(np.arange(m), 2))), shape=(n, m))
    U = (U @ sp.diags(np.where(left == right, .5, 2**-.5))).tocsr()
    M = (U.T @ C @ U).tocsr()
    if m < 35:
        _, vecs = np.linalg.eigh(M.toarray())
    else:
        _, vecs = eigsh(M, k=3, which="SA", tol=2e-13,
                        v0=np.random.default_rng(599).standard_normal(m))
    w = vecs[:, int(sign == 1)]
    mean = U.T @ np.ones(n)/math.sqrt(n)
    a = float(10*center)

    def op(x):
        return M @ x - a*x + 2*a*(mean*np.sum(mean*x)+w*np.sum(w*x))

    operator = LinearOperator((m, m), matvec=op, dtype=float)
    v = [round(x*10**43) for x in U @ w]
    starts, cols, coeffs = C.indptr.tolist(), C.indices.tolist(), C.data.tolist()
    num, den = center.numerator, center.denominator
    for _ in range(5):
        total = sum(v)
        v = [n*x-total for x in v]
        assert sum(v) == 0 and all(v[j] == sign*v[i] for i, j in enumerate(perm))
        cv = [sum(coeffs[j]*v[cols[j]] for j in range(l, r))
              for l, r in zip(starts, starts[1:])]
        residual = [den*y-10*num*x for x, y in zip(v, cv)]
        if 10**70*sum(y*y for y in residual) < 100*den**2*sum(x*x for x in v):
            return v
        rhs = U.T @ np.array([y/den for y in residual])
        d, flag = cg(operator, rhs, rtol=2e-12, atol=0)
        assert flag == 0
        v = [x-round(c) for x, c in zip(v, U @ d)]
    raise ArithmeticError("Insufficient residual accuracy")


def main():
    with TABLE.open(newline="") as f:
        rows = {(int(r["k"]), Fraction(r["lambda"]), int(r["parity"])): r
                for r in csv.DictReader(f)}
    previous = {j: 2000+200*j for j in (0, 1, 5, 10, 20, 50)}
    for k in range(4, 13):
        index = {t: i for i, t in enumerate(trees(k))}
        mirror_perm = np.array([index[mirror(t)] for t in index])
        alpha, sigma = laplacian(index, False), laplacian(index, True)
        assert np.all(alpha.diagonal() == k-2)
        rot = polygon_rotation(index, k)
        assert (alpha-alpha[rot, :][:, rot]).nnz == 0
        for j, lower in previous.items():
            C = 10*alpha+j*sigma
            assert (C-C[mirror_perm, :][:, mirror_perm]).nnz == 0
            key = (k, Fraction(j, 10))
            row = rows[key+(1,)]
            t = int(row["threshold_milli"])
            assert lower == int(row["prev_lower_milli"])
            assert schur(C, k, t, lower) >= k-3-int(j == 0)
            for sign in ([1, -1] if j == 0 else [1]):
                row = rows[key+(sign,)]
                a = Fraction(int(row["numer"]), int(row["denom"]))
                assert TOL < a and a+TOL < Fraction(t, 1000)
                v = witness(C, mirror_perm, sign, a)
                if j == 0 and sign == 1:
                    assert a+Fraction(1, 1000) < Fraction(t, 1000)
                    assert 100*abs(sum(x*v[i] for x, i in zip(v, rot))) < 99*sum(x*x for x in v)
                previous[j] = min(previous[j], math.floor(1000*(a-TOL)))
        print(f"k={k}  six Schur bounds and seven residuals verified", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable all proof checks")
    main()

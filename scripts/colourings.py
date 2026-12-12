"""Finite samples of exact basin indicators. Abort on unclassified starts."""

def step(n):
    return n // 2 if n % 2 == 0 else (3*n - 1) // 2


def classify(limit):
    basin = {}
    for root, length in [(1, 1), (5, 3), (17, 11)]:
        n = root
        for _ in range(length):
            assert n not in basin
            basin[n] = root
            n = step(n)
        assert n == root
    for start in range(1, limit + 1):
        path = []
        n = start
        while n not in basin:
            if len(path) >= 10000:
                raise RuntimeError(f"unclassified start {start}")
            path.append(n)
            n = step(n)
        for x in path:
            basin[x] = basin[n]
    return basin


def sample(size):
    basin = classify(3*size+4)
    for targets in [{5}, {17}, {5, 17}]:
        def f(n):
            return int(basin[n] in targets)

        def g(n):
            return f(n+1)-f(n)

        for n in range(1, size+1):
            assert g(n) == g(2*n)+g(2*n+1)
            assert sum(g(3*n+1+j) for j in range(3)) == g(2*n+1)+g(2*n+2)
        print(sorted(targets), "first 32", "".join(str(f(i)) for i in range(1, 33)),
              "changes", sum(abs(g(n)) for n in range(1, size+1)),
              "signed sum", sum(g(n) for n in range(1, size+1)))


if __name__ == "__main__":
    sample(65536)

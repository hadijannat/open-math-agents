"""Enumerate ordered cross-ray edges and count compatible partners, using integers only."""
from collections import defaultdict


def count(n):
    rows = defaultdict(set)
    selected = defaultdict(set)
    for i in range(n):
        for j in range(n):
            if i % 16 != j % 16:
                rows[i + j].add((i, j))
            a, b = (i, j) if i + j < n else (n - 1 - i, n - 1 - j)
            if a % 8 != (a + b) // 2 % 8:
                assert (i, j) in rows[i + j]
                selected[i + j].add((i, j))

    def eligible(groups):
        return sum(len(row) - 1 - ((j, i) in row)
                   for row in groups.values() for i, j in row)

    return eligible(selected), eligible(rows)


if __name__ == "__main__":
    n = 350
    selected, cross = count(n)
    assert selected == 21_678_842 and 2 * selected > n**3
    assert cross == 25_004_840
    print(f"At n = {n}, the threshold is {n**3 // 2:,}.")
    print(f"Selected pairs {selected:,}. All eligible cross-ray pairs {cross:,}.")

"""List pair-once schedules up to renaming, using zero-based participant labels."""
import argparse
import json
from itertools import combinations, permutations


def generate(n):
    """Yield each representative as a tuple of rounds, with singleton blocks included."""
    if n < 0:
        raise ValueError("The participant count must be nonnegative")
    pairs = list(combinations(range(n), 2))
    pair_index = {p: i for i, p in enumerate(pairs)}

    def partitions(blocks, x):
        if x == n:
            yield blocks
            return
        yield from partitions(blocks + ((x,),), x + 1)
        for j, block in enumerate(blocks):
            larger = blocks[:j] + (block + (x,),) + blocks[j + 1:]
            yield from partitions(larger, x + 1)

    by_mask = {}
    for blocks in partitions((), 0):
        mask = sum(1 << pair_index[p] for b in blocks for p in combinations(b, 2))
        by_mask[mask] = blocks
    containing = [[r for r in by_mask if r & (1 << i)] for i in range(len(pairs))]
    images = []
    for perm in permutations(range(n)):
        moved = [pair_index[tuple(sorted((perm[i], perm[j])))] for i, j in pairs]
        images.append({r: sum(1 << moved[i] for i in range(len(pairs)) if r & (1 << i))
                       for r in by_mask})
    visited = set()

    def visit(remaining, chosen):
        if remaining:
            pivot = (remaining & -remaining).bit_length() - 1
            for r in containing[pivot]:
                if r & remaining == r:
                    yield from visit(remaining ^ r, chosen + (r,))
            return
        if tuple(sorted(chosen)) in visited:
            return
        visited.update(tuple(sorted(image[r] for r in chosen)) for image in images)
        schedule = tuple(by_mask[r] for r in chosen)
        yield schedule
        yield schedule + (by_mask[0],)

    yield from visit((1 << len(pairs)) - 1, ())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("participants", type=int)
    parser.add_argument("--count", action="store_true", help="print only the number of schedules")
    args = parser.parse_args()
    schedules = generate(args.participants)
    if args.count:
        print(sum(1 for _ in schedules))
    else:
        for schedule in schedules:
            print(json.dumps(schedule))

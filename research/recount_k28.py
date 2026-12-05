"""Independent exact crossing recount for the pinned Aichholzer witness."""

from itertools import combinations
from pathlib import Path
import re

POINTS = [
    (724, 2830), (729, 2793), (738, 2827), (728, 2847),
    (707, 2713), (750, 2804), (727, 2848), (712, 2728),
    (747, 2801), (720, 2857), (718, 2788), (765, 2815),
    (720, 2864), (63, 243), (832, 2819), (717, 2893),
    (607, 2356), (778, 2809), (707, 2937), (334, 1282),
    (922, 2826), (702, 2967), (31, 119), (855, 2819),
    (693, 3015), (0, 0), (2707, 2969), (697, 2993),
]


def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def proper_cross(a, b, c, d):
    return orient(a, b, c) * orient(a, b, d) < 0 and orient(c, d, a) * orient(c, d, b) < 0


def main():
    root = Path(__file__).resolve().parents[1]
    yaml_text = (root / "research" / "rectilinear-crossing-28-upper-7234.yml").read_text()
    yaml_data = yaml_text.split("  data: |\n", 1)[1].split("\nsubmitted_by:", 1)[0]
    source_points = [tuple(map(int, line.strip().split(",")))
                     for line in yaml_data.splitlines() if line.strip()]
    lean_text = (root / "LeanGeometricGraphTheory" / "Best028Data.lean").read_text()
    lean_def = lean_text.split("def best028 :", 1)[1].split("theorem best028_generalPosition", 1)[0]
    lean_points = [tuple(map(int, pair)) for pair in re.findall(r"⟨(-?\d+),\s*(-?\d+)⟩", lean_def)]
    assert source_points == POINTS == lean_points
    assert len(POINTS) == 28 and len(set(POINTS)) == 28
    assert all(orient(POINTS[i], POINTS[j], POINTS[k]) != 0
               for i, j, k in combinations(range(28), 3))
    crossings = 0
    by_first_two = [[0 for _ in POINTS] for _ in POINTS]
    for a, b, c, d in combinations(range(28), 4):
        hit = int(
            proper_cross(POINTS[a], POINTS[b], POINTS[c], POINTS[d])
            or proper_cross(POINTS[a], POINTS[c], POINTS[b], POINTS[d])
            or proper_cross(POINTS[a], POINTS[d], POINTS[b], POINTS[c])
        )
        crossings += hit
        by_first_two[a][b] += hit
    print(f"source_matches_yaml_and_lean={source_points == lean_points}")
    print(f"points={len(POINTS)} distinct={len(set(POINTS))} crossings={crossings}")
    print("by_first_two=")
    for row in by_first_two:
        print("[" + ", ".join(map(str, row)) + "],")
    assert crossings == 7234


if __name__ == "__main__":
    main()

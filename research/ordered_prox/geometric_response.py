"""Streaming public best response to the bilateral geometric comparison law."""

from __future__ import annotations

import json
from dataclasses import dataclass
from pathlib import Path


@dataclass
class Controller:
    first: bool
    score: int = 0
    lower: int | None = None
    upper: int | None = None
    side: bool | None = None
    reflected_frontier: int = 0

    def prediction(self, remaining: int) -> bool:
        if self.side is None:
            return self.first
        if self.lower is not None and self.upper is not None:
            if self.upper - self.lower != 1:
                raise ArithmeticError("an action change must determine one integer cell")
            return self.upper <= self.score
        reflected = self.score if self.side else -self.score
        if reflected >= self.reflected_frontier:
            return self.side
        if reflected != self.reflected_frontier - 1:
            raise ArithmeticError("unit losses must reach the next adjacent query")
        return not self.side if remaining >= 3 else self.side

    def observe(self, action: bool, prediction: bool) -> None:
        if self.side is None:
            self.side = action
        if action:
            self.upper = self.score if self.upper is None else min(self.upper, self.score)
        else:
            self.lower = self.score if self.lower is None else max(self.lower, self.score)
        if action == self.side:
            reflected = self.score if self.side else -self.score
            self.reflected_frontier = min(self.reflected_frontier, reflected)
        self.score += -1 if prediction else 1


def trace(horizon: int, cell: int, first: bool) -> dict:
    controller = Controller(first)
    losses, mistakes = [], 0
    for time in range(horizon):
        prediction = controller.prediction(horizon - time)
        losses.append(-1 if prediction else 1)
        # The environment supplies its private comparison only afterward.
        observed = cell <= controller.score
        mistakes += int(observed != prediction)
        controller.observe(observed, prediction)
    return {
        "horizon": horizon,
        "cell": cell,
        "first": first,
        "losses": losses,
        "mistakes": mistakes,
        "final_score": controller.score,
    }


def run() -> dict:
    from verify_geometric_response import verify_artifact

    horizons = (*range(1, 17), 24, 32, 64, 128)
    artifact = {
        "protocol": "geometric-public-response-v1",
        "date": "2026-12-16",
        "base_research_commit": "a78868b",
        "scope": "exact trajectories; not performance or universal proof by sampling",
        "horizons": list(horizons),
        "cases": [
            trace(t, k, first)
            for t in horizons
            for k in range(1 - t, t + 1)
            for first in (True, False)
        ],
    }
    verify_artifact(artifact)
    return artifact


if __name__ == "__main__":
    target = Path(__file__).parent / "results" / "geometric_response.json"
    target.write_text(json.dumps(run(), separators=(",", ":")) + "\n")

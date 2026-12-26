# Written on the Wall II Conjecture 193 Disproof in Lean 4

Formalization in Lean 4 (`v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of the disproof of **Written on the Wall II Conjecture 193** (`WrittenOnTheWallII.GraphConjecture193.conjecture193`), matching the statement in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture193.lean).

## Theorem

```lean
theorem WrittenOnTheWallII.GraphConjecture193.conjecture193 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let M := Finset.univ.filter fun v => ∀ w, indepNeighborsCard G w ≤ indepNeighborsCard G v
      1 + (degreeSequence Gᶜ).getD (Fintype.card α - 2) 0 ≤ M.card →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian
```

## Proof Overview

We construct the 18-vertex connected graph $G$ on `Fin 18` consisting of two copies of the 8-cycle $u_0 \dots u_7$ with chords $u_1 u_7$ and $u_3 u_5$ (vertices $\{0,\dots,7\}$ and $\{8,\dots,15\}$), joined by paths of length 2 between the two copies of $u_0$ (via vertex $16$) and the two copies of $u_4$ (via vertex $17$).

1. **Local independence**: Every vertex has `indepNeighborsCard G v = 2`, so $M = V(G)$ and $|M| = 18$.
2. **Complement degree sequence**: The degrees in $G$ are twelve $3$'s and six $2$'s, so $\overline{G}$ has degree sequence twelve $14$'s followed by six $15$'s, giving $\Sigma(\overline{G}) = 15$ and $1 + 15 \le 18$.
3. **No Hamiltonian path**: Any Hamiltonian path visits both $16$ and $17$; reversing if necessary so $16$ precedes $17$, the non-empty segment strictly between $16$ and $17$ must lie wholly in one 8-vertex copy, forcing the prefix and suffix into the opposite copy and hence forcing a Hamiltonian path of one 8-vertex copy between $u_0$ and $u_4$, which does not exist.

## References

- Ermelinda DeLaViña, *Written on the Wall II (Conjectures of Graffiti.pc)*, Conjecture 193.
- `google-deepmind/formal-conjectures`, `FormalConjectures/WrittenOnTheWallII/GraphConjecture193.lean`.

## Verification

```bash
lake build
```

- `Solution.lean`: 0 errors, 0 warnings, 0 `sorry`.
- Axioms: `propext`, `Classical.choice`, `Quot.sound`.
- `pp.all` signature and shared-definition comparison between `Challenge` and `Solution`: 0 diff.

## Contributions

洪浩淼 (Hong Haomiao)

Hong Haomiao directed the project and maintains the repository. Gemini Neon generated and debugged the Lean proofs. Codex reviewed the metadata, recompiled the Lean files and checked the target signatures and axioms. The intentional placeholders in `Challenge.lean` specify the comparison targets.

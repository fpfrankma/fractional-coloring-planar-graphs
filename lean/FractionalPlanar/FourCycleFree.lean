import Mathlib.Combinatorics.SimpleGraph.Basic

namespace FractionalPlanar

variable {V : Type*}

/-- A four-cycle means a subgraph cycle. In a simple graph the cyclic edges
already force adjacent vertices to differ, so only the two opposite pairs
require explicit inequalities. Chords are allowed. -/
def FourCycleFree (G : SimpleGraph V) : Prop :=
  ∀ u v w z, u ≠ w → v ≠ z → G.Adj u v → G.Adj v w → G.Adj w z → ¬ G.Adj z u

end FractionalPlanar

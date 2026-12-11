import Mathlib

-- Column submatrix `B[:,S]` for `S ⊆ O = {1,…,n}` (note, Sec. 2).
def KL.cols {k n : ℕ} (B : Matrix (Fin k) (Fin n) (ZMod 2)) (S : Finset (Fin n)) :
    Matrix (Fin k) S (ZMod 2) :=
  B.submatrix id (fun s : S => (s : Fin n))

-- Lemma 3: for binary matrices `B, C` of the same size, equal ranks of all column
-- submatrices, equal kernels, and equal row spaces are equivalent.
def wishpool_target_prop : Prop :=
  ∀ (k n : ℕ) (B C : Matrix (Fin k) (Fin n) (ZMod 2)),
    List.TFAE
      [ ∀ S : Finset (Fin n), (KL.cols B S).rank = (KL.cols C S).rank,
        LinearMap.ker B.mulVecLin = LinearMap.ker C.mulVecLin,
        Submodule.span (ZMod 2) (Set.range B) = Submodule.span (ZMod 2) (Set.range C) ]

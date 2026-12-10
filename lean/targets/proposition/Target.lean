import Mathlib

open scoped LinearAlgebra.Projectivization

noncomputable def favacchioProjectivize {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (f : V ≃ₗ[ℂ] W) : (ℙ ℂ V) ≃ (ℙ ℂ W) where
  toFun := Projectivization.map f.toLinearMap f.injective
  invFun := Projectivization.map f.symm.toLinearMap f.symm.injective
  left_inv := by
    intro p
    induction p using Projectivization.ind with
    | h v hv => simp only [Projectivization.map_mk, LinearEquiv.coe_coe, f.symm_apply_apply]
  right_inv := by
    intro p
    induction p using Projectivization.ind with
    | h v hv => simp only [Projectivization.map_mk, LinearEquiv.coe_coe, f.apply_symm_apply]

/-- An edge projects from one plane to another along a third plane. Its linear lift
takes each vector to a vector that differs from it by an element of the center. -/
inductive FavacchioProjectionWord {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    (L : ι → Submodule ℂ E) :
    (i j : ι) → ((ℙ ℂ (L i)) ≃ (ℙ ℂ (L j))) → Prop
  | empty (i : ι) : FavacchioProjectionWord L i i (Equiv.refl _)
  | edge {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (f : (L i) ≃ₗ[ℂ] (L j))
      (hf : ∀ x : L i, (f x : E) - (x : E) ∈ L k) :
      FavacchioProjectionWord L i j (favacchioProjectivize f)
  | comp {i j k : ι} {p : (ℙ ℂ (L i)) ≃ (ℙ ℂ (L j))}
      {q : (ℙ ℂ (L j)) ≃ (ℙ ℂ (L k))} :
      FavacchioProjectionWord L i j p → FavacchioProjectionWord L j k q →
        FavacchioProjectionWord L i k (p.trans q)

/-- The group of projective permutations obtained from closed projection words. -/
def favacchioProjectionGroup {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    (L : ι → Submodule ℂ E) (base : ι) : Subgroup (Equiv.Perm (ℙ ℂ (L base))) :=
  Subgroup.closure {p | FavacchioProjectionWord L base base p}

universe u v

/-- Favacchio Conjecture 5.16 over the complex numbers. -/
def wishpool_target_prop : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ι : Type v) [Finite ι] (n : ℕ),
    2 ≤ n → Even n →
    ∀ (L : ι → Submodule ℂ E),
      Module.finrank ℂ E = 2 * n + 2 →
      (∀ i, Module.finrank ℂ (L i) = n + 1) →
      Pairwise (fun i j => Disjoint (L i) (L j)) →
      ∀ base : ι, Finite (favacchioProjectionGroup L base) →
        IsCyclic (favacchioProjectionGroup L base)

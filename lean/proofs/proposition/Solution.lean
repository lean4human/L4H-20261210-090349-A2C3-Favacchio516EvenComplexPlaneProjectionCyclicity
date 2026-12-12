-- trureturing-ref: 76d1f264787e2e77f8e41874d41b5ceb1bae65eb
import Target
import D5.S3.Geometry.Projective.CentralProjectionWords

open SkewPlaneProjections
open scoped LinearAlgebra.Projectivization

private theorem favacchioProjectionWord_iff_native {E ι : Type*}
    [AddCommGroup E] [Module ℂ E] (L : ι → Submodule ℂ E)
    (hc : ∀ i j, i ≠ j → IsCompl (L i) (L j)) {i j : ι}
    {p : (ℙ ℂ (L i)) ≃ (ℙ ℂ (L j))} :
    FavacchioProjectionWord L i j p ↔ ProjectionWord L hc i j p := by
  constructor
  · intro hw
    induction hw with
    | empty i => exact .empty i
    | @edge i j k hij hik hjk f hf =>
      let g := centralProjection (L i) (L j) (L k) (hc i k hik) (hc j k hjk)
      have hfg : f = g := by
        apply LinearEquiv.ext
        intro x
        apply Subtype.ext
        exact ((projectionAlong_eq_iff (hc j k hjk) x (f x) (f x).2).mpr (hf x)).symm
      rw [hfg]
      change ProjectionWord L hc i j (projectiveCentralProjection L hc hik hjk)
      exact ProjectionWord.edge (L := L) (hc := hc) hij hik hjk
    | comp _ _ ih₁ ih₂ => exact .comp ih₁ ih₂
  · intro hw
    induction hw with
    | empty i => exact .empty i
    | @edge i j k hij hik hjk =>
      let g := centralProjection (L i) (L j) (L k) (hc i k hik) (hc j k hjk)
      change FavacchioProjectionWord L i j (favacchioProjectivize g)
      refine FavacchioProjectionWord.edge hij hik hjk g ?_
      intro x
      exact (projectionAlong_eq_iff (hc j k hjk) x (g x) (g x).2).mp rfl
    | comp _ _ ih₁ ih₂ => exact .comp ih₁ ih₂

private theorem favacchioProjectionGroup_eq_native {E ι : Type*}
    [AddCommGroup E] [Module ℂ E] (L : ι → Submodule ℂ E)
    (hc : ∀ i j, i ≠ j → IsCompl (L i) (L j)) (base : ι) :
    favacchioProjectionGroup L base = projectionWordGroup L hc base := by
  have hwords :
      {p | FavacchioProjectionWord L base base p} =
        (projectionWordGroup L hc base : Set (Equiv.Perm (ℙ ℂ (L base)))) := by
    apply Set.ext
    intro p
    change FavacchioProjectionWord L base base p ↔ ProjectionWord L hc base base p
    exact favacchioProjectionWord_iff_native L hc
  unfold favacchioProjectionGroup
  rw [hwords, Subgroup.closure_eq]

theorem wishpool_solution : wishpool_target_prop := by
  intro E _ _ _ ι _ n hn heven L hE hL hskew base hfin
  let hc := skewPlaneComplements L hE hL hskew
  have heq := favacchioProjectionGroup_eq_native L hc base
  have hfinNative : Finite (projectionWordGroup L hc base) := by
    rw [← heq]
    exact hfin
  letI := hfinNative
  rw [heq]
  exact finite_projectionWordGroup_isCyclic n hn heven L hE hL hskew base

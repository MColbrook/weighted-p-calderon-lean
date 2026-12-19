module

public import LocalBoundaryCauchy

/-!
# Actual side and boundary-face transport in a flattening chart

The true inverse partial homeomorphism maps the positive chart side into
the actual physical domain and the flat face into its actual frontier.
Closure and strict side separation prove the latter; no boundary mapping
certificate is supplied. Author: Codex AI. Reuses
pinned Mathlib closure transport and the attributed flat-face geometry.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Set

variable {n : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false

theorem inverse_chart_positive_mapsTo (Ω : Set (CalderonN.X n))
    (e : OpenPartialHomeomorph (CalderonN.X n) (CalderonN.X n)) (i : Fin n)
    (hside : ∀ x ∈ e.source, x ∈ Ω ↔ 0 < e x i) :
    MapsTo e.symm (e.target ∩ {y | 0 < y i}) Ω := by
  intro y hy
  apply (hside (e.symm y) (e.map_target hy.1)).mpr
  rw [e.right_inv hy.1]
  exact hy.2

theorem inverse_chart_face_mem_frontier (Ω : Set (CalderonN.X n))
    (e : OpenPartialHomeomorph (CalderonN.X n) (CalderonN.X n)) (i : Fin n)
    (hside : ∀ x ∈ e.source, x ∈ Ω ↔ 0 < e x i)
    (y : CalderonN.X n) (hy : y ∈ CalderonPatch.boundaryFace e.target i) :
    e.symm y ∈ frontier Ω := by
  have hycl : y ∈ closure (e.target ∩ {z | 0 < z i}) :=
    CalderonPatch.boundaryFace_subset_closure_positive e.open_target hy
  have hcl : e.symm y ∈ closure Ω :=
    closure_mono (image_subset_iff.mpr (inverse_chart_positive_mapsTo Ω e i hside))
      (mem_closure_image (e.symm.continuousAt hy.1) hycl)
  have hnot : e.symm y ∉ Ω := by
    intro hxΩ
    have hp := (hside (e.symm y) (e.map_target hy.1)).mp hxΩ
    have hy0 : y i = 0 := hy.2
    rw [e.right_inv hy.1,hy0] at hp
    exact (lt_irrefl (0 : ℝ)) hp
  rw [frontier]
  exact ⟨hcl,fun hi ↦ hnot (interior_subset hi)⟩

end WeightedCalderon.ConductivityMetric

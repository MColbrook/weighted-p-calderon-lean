module
public import SupportedFiniteScalarCutoffHolder
public import FiniteScalarReflectionCompactSupport
public import LocalFiniteOrderHalfspaceScalarExtension

/-! Genuine LOCAL compact Ck,alpha SCALAR extension from ACTUAL relative
closed-halfspace regularity and ACTUAL kth within-jet Holder control.
All lower jet budgets, scalar cutoff products, derivative support bounds and
ambient scalar regularity are CONSTRUCTED. The same scalar and every real jet
are preserved near K, and actual ambient kth derivative is globally Holder
at the SAME exponent. No higher regularity/jet/extension/bound certificate.
Constants here follow f; no stronger family-uniform operator norm is claimed.
Codex AI; attributed Mathlib/PDEAtlas and reviewed
actual scalar extension, support, compact derivative and Holder proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric
open scoped ContDiff Topology NNReal
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_local_compact_finite_order_halfspace_holder_scalar_extension
    {n : ℕ} (i : Fin n) (k : ℕ)
    (K U : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ContDiffOn ℝ k f ({x | 0 ≤ x i}∩U))
    (C a : ℝ≥0) (ha : a ≤ 1)
    (hTop : HolderOnWith C a
      (iteratedFDerivWithin ℝ k f {x | 0 ≤ x i}) ({x | 0 ≤ x i}∩U)) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin n)))
      (F : EuclideanSpace ℝ (Fin n) → ℝ) (A : ℝ≥0) (M : ℝ),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ ContDiff ℝ k F ∧
      HasCompactSupport F ∧ tsupport F ⊆ U ∧
      EqOn F f (V∩{x | 0 ≤ x i}) ∧
      HolderWith A a (iteratedFDeriv ℝ k F) ∧ 0 ≤ M ∧
      (∀ j ≤ k,∀ x,‖iteratedFDeriv ℝ j F x‖ ≤ M) ∧
      ∀ j ≤ k,∀ x∈V∩{x | 0 ≤ x i},
        iteratedFDerivWithin ℝ j f {y | 0 ≤ y i} x=iteratedFDeriv ℝ j F x := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 ≤ x i}
  obtain ⟨V0,G,hV0,hKV0,hV0U,hG,hGc,hGU,hGMatch,hGJets⟩ :=
    exists_actual_local_finite_order_halfspace_scalar_extension i k K U hK hU hKU f hf
  have hGTop : HolderOnWith C a (iteratedFDeriv ℝ k G) (S∩V0) := by
    intro x hx y hy
    have hx0 : x∈V0∩S := ⟨hx.2,hx.1⟩
    have hy0 : y∈V0∩S := ⟨hy.2,hy.1⟩
    have hxU : x∈S∩U := ⟨hx.1,hV0U hx.2⟩
    have hyU : y∈S∩U := ⟨hy.1,hV0U hy.2⟩
    simpa only [hGJets k le_rfl x hx0,hGJets k le_rfl y hy0] using hTop x hxU y hyU
  obtain ⟨χ,V,hχ,hχc,hχV0,hV,hKV,hVV0,hχOne,_⟩ :=
    Extension.exists_cutoff_one_near_compact K V0 hK hV0 hKV0
  let H := fun x => χ x*G x
  obtain ⟨CH,hH,hHc,hHV0,hHHolder⟩ :=
    exists_actual_supported_finite_scalar_cutoff_top_holder k S V0 hV0
      χ hχ hχc hχV0 G hG hGc C a ha hGTop
  have hHWithin : HolderOnWith CH a (iteratedFDerivWithin ℝ k H S) S := by
    intro x hx y hy
    rw [iteratedFDerivWithin_eq_iteratedFDeriv
        (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace i) hH.contDiffAt hx,
      iteratedFDerivWithin_eq_iteratedFDeriv
        (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace i) hH.contDiffAt hy]
    exact hHHolder x hx y hy
  obtain ⟨Cext,hExt⟩ :=
    exists_uniform_actual_compact_finite_order_halfspace_holder_scalar_extension i k CH a
  obtain ⟨g,Mg,hg,hgc,hLiteral,hgEq,hgHolder,hMg,hgBound,hgJets⟩ :=
    hExt H hH.contDiffOn hHc hHWithin
  obtain ⟨A,hF,hFc,hFUniv,hFHolder⟩ :=
    exists_actual_supported_finite_scalar_cutoff_top_holder k univ univ isOpen_univ
      χ hχ hχc (subset_univ _) g hg hgc Cext a ha
      (by simpa only [univ_inter] using hgHolder.holderOnWith univ)
  let F := fun x => χ x*g x
  have hFU : tsupport F ⊆ U := tsupport_mul_subset_left.trans (hχV0.trans hV0U)
  have hFMatch : EqOn F f (V∩S) := by
    intro x hx
    change χ x*g x=f x
    rw [hχOne hx.1,one_mul]
    refine (hgEq hx.2).trans ?_
    change χ x*G x=f x
    rw [hχOne hx.1,one_mul]
    exact hGMatch ⟨hVV0 hx.1,hx.2⟩
  obtain ⟨M,hM,hBound⟩ := exists_actual_finite_order_compact_jet_bound k F hF hFc
  refine ⟨V,F,A,M,hV,hKV,hVV0.trans hV0U,hF,hFc,hFU,hFMatch,
    holderOnWith_univ.mp hFHolder,hM,hBound,?_⟩
  intro j hj x hx
  have hGerm : f=ᶠ[𝓝[S]x]F := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hx.1),self_mem_nhdsWithin]
      with y hyV hyS
    exact (hFMatch ⟨hyV,hyS⟩).symm
  have hJet : iteratedFDerivWithin ℝ j f S x=iteratedFDerivWithin ℝ j F S x :=
    hGerm.iteratedFDerivWithin_eq (hFMatch hx).symm j
  have hFj : ContDiff ℝ j F := hF.of_le (by exact_mod_cast hj)
  exact hJet.trans (iteratedFDerivWithin_eq_iteratedFDeriv
    (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace i) hFj.contDiffAt hx.2)

end WeightedCalderon.CriticalRegularity

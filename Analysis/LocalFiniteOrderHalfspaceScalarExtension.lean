module
public import FiniteOrderClosedHalfspaceScalarExtension
public import SourceExtension

/-! Genuine LOCAL finite-order relative closed-halfspace scalar extension.
Actual localization with a true compact cutoff gives an ENTIRE relative Ck
scalar by zero germs; the finite reflection theorem extends it; a literal
scalar product gives compact ambient Ck, preserving the SAME scalar near K.
All actual iterated within derivatives through order k are identified with
the real ambient derivatives of that SAME extension. No prescribed jet,
ambient regularity, smooth-infinity or bounded-derivative certificate.
Codex AI; attributed Root relative cutoff gluing,
Mathlib within-jet locality and PDEAtlas finite weighted reflection reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_finite_relative_cutoff_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (S U : Set E) (hU : IsOpen U)
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ⊆U)
    (f : E → ℝ) (hf : ContDiffOn ℝ k f (S∩U)) :
    ContDiffOn ℝ k (fun x => χ x*f x) S := by
  intro x hx
  by_cases hxU : x∈U
  · have hLocal : ContDiffWithinAt ℝ k (fun y => χ y*f y) (S∩U) x :=
      ((hχ.of_le (by simp)).contDiffOn.mul hf) x ⟨hx,hxU⟩
    exact (contDiffWithinAt_inter (hU.mem_nhds hxU)).mp hLocal
  · have hxK : x∉tsupport χ := fun h => hxU (hχU h)
    have he : (fun y => χ y*f y)=ᶠ[𝓝 x]fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hxK] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
    have hZero : ContDiffAt ℝ k (fun _ : E => (0 : ℝ)) x := contDiffAt_const
    exact (hZero.congr_of_eventuallyEq he).contDiffWithinAt

theorem exists_actual_local_finite_order_halfspace_scalar_extension
    {n : ℕ} (i : Fin n) (k : ℕ)
    (K U : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K⊆U)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ContDiffOn ℝ k f ({x | 0≤x i}∩U)) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen V ∧ K⊆V ∧ V⊆U ∧
      ContDiff ℝ k g ∧ HasCompactSupport g ∧ tsupport g⊆U ∧
      EqOn g f (V∩{x | 0≤x i}) ∧
      ∀ j≤k,∀ x∈V∩{x | 0≤x i},
        iteratedFDerivWithin ℝ j f {y | 0≤y i} x=iteratedFDeriv ℝ j g x := by
  obtain ⟨χ,V,hχ,hχc,hχU,hV,hKV,hVU,hOne,_⟩ :=
    Extension.exists_cutoff_one_near_compact K U hK hU hKU
  let F (x : EuclideanSpace ℝ (Fin n)) := χ x*f x
  have hF : ContDiffOn ℝ k F {x | 0≤x i} :=
    actual_finite_relative_cutoff_contDiffOn k {x | 0≤x i} U hU χ hχ hχc hχU f hf
  obtain ⟨G,hG,hGEq⟩ :=
    exists_actual_finite_order_closed_halfspace_scalar_extension i k F hF
  let g (x : EuclideanSpace ℝ (Fin n)) := χ x*G x
  have hg : ContDiff ℝ k g := (hχ.of_le (by simp)).mul hG
  have hgc : HasCompactSupport g := hχc.mul_right
  have hgU : tsupport g⊆U := tsupport_mul_subset_left.trans hχU
  have hMatch : EqOn g f (V∩{x | 0≤x i}) := by
    intro x hx
    dsimp only [g]
    rw [hOne hx.1,hGEq hx.2]
    change 1*(χ x*f x)=f x
    rw [hOne hx.1,one_mul,one_mul]
  refine ⟨V,g,hV,hKV,hVU,hg,hgc,hgU,hMatch,?_⟩
  intro j hj x hx
  have hGerm : f=ᶠ[𝓝[{y | 0≤y i}]x]g := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hx.1),self_mem_nhdsWithin]
      with y hyV hyHalf
    exact (hMatch ⟨hyV,hyHalf⟩).symm
  have hJet : iteratedFDerivWithin ℝ j f {y | 0≤y i} x =
      iteratedFDerivWithin ℝ j g {y | 0≤y i} x :=
    hGerm.iteratedFDerivWithin_eq (hMatch hx).symm j
  have hgj : ContDiff ℝ j g := hg.of_le (by exact_mod_cast hj)
  exact hJet.trans (iteratedFDerivWithin_eq_iteratedFDeriv
    (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace i) hgj.contDiffAt hx.2)

end WeightedCalderon.CriticalRegularity

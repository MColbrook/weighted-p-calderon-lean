module
public import PhysicalChartGreenIntegral
public import Proof.CalderonPatch.BoundaryGreenBox

/-! Actual PHYSICAL matrix Green pairing on a genuine normal half box.
Only the actual second trial's support above the bottom face is needed;
its ambient continuation may extend to negative heights. The physical
inward relation, real compact-support cancellation, true volume change,
measure-preserving Euclidean coordinates and the proved normal-box Green
formula derive the measured face term. No manifold DirichletData,
coordinate-volume, boundary-energy or conormal certificate is supplied.
Normal metric smoothness/block and the real box/source geometry are
explicit here, supplied by the actual source normal-chart construction.
New Codex AI; the coordinate restriction proof
adapts the attributed BSD-3-Clause OpenAICalderon NativeBoundaryGreen
and BoundaryGreenBox (606ebcb3305a1780744151f8455e6ab81243e8fc),
retaining actual Mathlib Jacobian/PiLp integral calculus. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff Topology InnerProductSpace Gradient Distributions
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance physicalNormalBoxDim : NeZero (m+1) := ⟨by omega⟩

theorem physical_matrix_Green_normal_box
    (D : SmoothBoundedDomain (m+1)) (hn : 2 < m+1)
    (A : CalderonN.MetricField (m+1)) (hA : CalderonN.SmoothMetric univ A)
    (Ψ : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hΨ : ContDiffOn ℝ ∞ Ψ Ψ.source) (hΨi : ContDiffOn ℝ ∞ Ψ.symm Ψ.target)
    (hG : CalderonN.SmoothMetric Ψ.source (CalderonN.pullbackMetric (conductivityMetricField A) Ψ))
    (hN : CalderonPatch.HasNormalMetricBlock 0
      (CalderonN.pullbackMetric (conductivityMetricField A) Ψ) Ψ.source)
    (hside : ∀ z∈Ψ.source,Ψ z∈(D.carrier : Set (Space (m+1))) ↔ 0 < z 0)
    {l r : Fin (m+1) → ℝ} (hlr : l≤r) (hl0 : l 0=0)
    (hBox : MapsTo (WithLp.toLp 2) (Icc l r) Ψ.source)
    (φ ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hSupport : ∀ x∈tsupport ψ.toFun,x∈Ψ.target ∧
      (∀ i : Fin (m+1),Ψ.symm x i<r i) ∧
      ∀ i : Fin (m+1),i≠0 → l i<Ψ.symm x i) :
    (∫ x in (D.carrier : Set (Space (m+1))),
      ⟪classicalSmoothMatrixFlux A φ.toFun x,gradient ψ.toFun x⟫_ℝ-
        ψ.toFun x*matrixBoundaryForcing A hA φ x)=
      -∫ y in Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0),
        ψ.toFun (Ψ (WithLp.toLp 2 (Fin.insertNth 0 (0 : ℝ) y)))*
          (CalderonN.chartVolume (CalderonN.pullbackMetric (conductivityMetricField A) Ψ)
              (WithLp.toLp 2 (Fin.insertNth 0 (0 : ℝ) y))*
            CalderonN.coordDeriv 0 (φ.toFun ∘ Ψ) (WithLp.toLp 2 (Fin.insertNth 0 (0 : ℝ) y))) := by
  let S := Ψ.source ∩ {z : Space (m+1) | 0 < z 0}
  let B := Set.pi univ (fun i : Fin (m+1) => Ioo (l i) (r i))
  let L := MeasurableEquiv.toLp 2 (Fin (m+1) → ℝ)
  let V : Set (Space (m+1)) := L.symm ⁻¹' B
  let G := CalderonN.pullbackMetric (conductivityMetricField A) Ψ
  let C : Space (m+1) → ℝ := fun z =>
    ψ.toFun (Ψ z)*(CalderonN.chartVolume G z*CalderonN.laplace G (φ.toFun ∘ Ψ) z)+
      ∑ i : Fin (m+1),CalderonN.coordDeriv i (ψ.toFun ∘ Ψ) z*
        CalderonN.divergenceFlux G (φ.toFun ∘ Ψ) z i
  have hB : IsOpen B := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  have hV : IsOpen V := hB.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin (m+1) => ℝ))
  have hVU : V ⊆ Ψ.source := by
    intro z hz
    have hh := Set.mem_pi.mp hz
    have hc : L.symm z∈Icc l r :=
      ⟨fun i => (hh i (mem_univ i)).1.le,fun i => (hh i (mem_univ i)).2.le⟩
    have ht := hBox hc
    change L (L.symm z)∈Ψ.source at ht
    rwa [L.apply_symm_apply] at ht
  have hVS : V ⊆ S := by
    intro z hz
    refine ⟨hVU hz,?_⟩
    have hp := (Set.mem_pi.mp hz 0 (mem_univ 0)).1
    change l 0<z 0 at hp
    exact hl0 ▸ hp
  have hS : MeasurableSet S :=
    (Ψ.open_source.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m+1))).continuous)).measurableSet
  have hZero (z : Space (m+1)) (hz : z∈S) (hzV : z∉V) : C z=0 := by
    have hnot : Ψ z∉tsupport ψ.toFun := by
      intro hs
      have hh := hSupport (Ψ z) hs
      have hU : ∀ i : Fin (m+1),z i<r i := by simpa only [Ψ.left_inv hz.1] using hh.2.1
      have hLo : ∀ i : Fin (m+1),i≠0 → l i<z i := by simpa only [Ψ.left_inv hz.1] using hh.2.2
      apply hzV
      apply Set.mem_pi.mpr
      intro i _
      change l i<z i ∧ z i<r i
      refine ⟨?_,hU i⟩
      by_cases hi : i=0
      · subst i
        exact hl0.symm ▸ hz.2
      · exact hLo i hi
    have hv : ψ.toFun (Ψ z)=0 := image_eq_zero_of_notMem_tsupport hnot
    have hd : gradient ψ.toFun (Ψ z)=0 := by
      rw [gradient,fderiv_of_notMem_tsupport ℝ hnot,map_zero]
    have he := physical_green_density_pullback_local_chart hn A hA Ψ hΨ hΨi φ ψ hz.1
    change |(CalderonN.coordinateJacobian Ψ z).det| *
      (⟪classicalSmoothMatrixFlux A φ.toFun (Ψ z),gradient ψ.toFun (Ψ z)⟫_ℝ-
        ψ.toFun (Ψ z)*matrixBoundaryForcing A hA φ (Ψ z))=C z at he
    rw [hv,hd,inner_zero_right,zero_mul,sub_zero,mul_zero] at he
    exact he.symm
  have hRestrict : (∫ z in S,C z)=∫ z in V,C z := by
    rw [←integral_indicator hS,←integral_indicator hV.measurableSet]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hzV : z∈V
    · rw [indicator_of_mem hzV,indicator_of_mem (hVS hzV)]
    · rw [indicator_of_notMem hzV]
      by_cases hz : z∈S
      · rw [indicator_of_mem hz,hZero z hz hzV]
      · rw [indicator_of_notMem hz]
  have hTop (i : Fin (m+1)) : EqOn
      (fun y => (ψ.toFun ∘ Ψ) (WithLp.toLp 2 (Fin.insertNth i (r i) y))) 0
      (Icc (l ∘ i.succAbove) (r ∘ i.succAbove)) := by
    intro y hy
    let z : Space (m+1) := WithLp.toLp 2 (Fin.insertNth i (r i) y)
    have hz : z∈Ψ.source := hBox (CalderonPatch.insertNth_mem_box i ⟨hlr i,le_rfl⟩ hy)
    change ψ.toFun (Ψ z)=0
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have ht := (hSupport (Ψ z) hs).2.1 i
    rw [Ψ.left_inv hz] at ht
    exact (lt_irrefl (r i)) (by simpa only [z,PiLp.toLp_apply,Fin.insertNth_apply_same] using ht)
  have hSide (i : Fin (m+1)) (hi : i≠0) : EqOn
      (fun y => (ψ.toFun ∘ Ψ) (WithLp.toLp 2 (Fin.insertNth i (l i) y))) 0
      (Icc (l ∘ i.succAbove) (r ∘ i.succAbove)) := by
    intro y hy
    let z : Space (m+1) := WithLp.toLp 2 (Fin.insertNth i (l i) y)
    have hz : z∈Ψ.source := hBox (CalderonPatch.insertNth_mem_box i ⟨le_rfl,hlr i⟩ hy)
    change ψ.toFun (Ψ z)=0
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have ht := (hSupport (Ψ z) hs).2.2 i hi
    rw [Ψ.left_inv hz] at ht
    exact (lt_irrefl (l i)) (by simpa only [z,PiLp.toLp_apply,Fin.insertNth_apply_same] using ht)
  have hg := CalderonPatch.greenIdentity_normalBox hlr hl0 Ψ.open_source hBox hG hN
    (φ.contDiff.comp_contDiffOn hΨ) (ψ.contDiff.comp_contDiffOn hΨ) hTop hSide
  calc
    _ = ∫ z in S,C z := physical_green_integral_in_local_normal_chart D hn A hA Ψ hΨ hΨi hside
      φ ψ (fun x hx => (hSupport x hx).1)
    _ = ∫ z in V,C z := hRestrict
    _ = ∫ y in B,C (WithLp.toLp 2 y) := by
      have him : L '' B=V := L.toEquiv.image_eq_preimage_symm B
      rw [←him]
      exact (PiLp.volume_preserving_toLp (Fin (m+1))).setIntegral_image_emb L.measurableEmbedding C B
    _ = ∫ y in Icc l r,C (WithLp.toLp 2 y) := setIntegral_congr_set Measure.univ_pi_Ioo_ae_eq_Icc
    _ = _ := hg

end WeightedCalderon.GreenSource

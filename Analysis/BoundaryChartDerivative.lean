module

public import WeakProblem
public import ChartBoundaryGeometry
public import LocalDiffeomorphDerivative
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! True boundary first-derivative information from an actual smooth
flattening chart. Actual identity on the original boundary fixes all
kernel directions of the actual normal covector. Actual interior-side
preservation gives the nonnegative inward normal derivative by a genuine
one-sided slope limit. No tangent-derivative, orientation or first-jet
identity is an assumption. Author: Codex AI;
reuses pinned Mathlib chain rules/slope limits and the attributed actual
partial-chart inverse and boundary-transport proofs. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

 theorem derivative_nonneg_of_positive_side (q : ℝ → ℝ) (dq : ℝ)
    (hd : HasDerivAt q dq 0) (h0 : q 0 = 0)
    (hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ q t) : 0 ≤ dq := by
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [hpos,self_mem_nhdsWithin] with t ht ht0
  simpa only [zero_add,h0,sub_zero,smul_eq_mul] using
    mul_nonneg (inv_nonneg.mpr (le_of_lt ht0)) ht

variable {n : ℕ} [NeZero n]

 theorem actual_boundary_normal_data
    (hn : 2 ≤ n) (Ω U : Set (Space n)) (hU : IsOpen U)
    (e : OpenPartialHomeomorph (Space n) (Space n))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (i : Fin n)
    (hside : ∀ x ∈ e.source, x ∈ Ω ↔ 0 < e x i)
    (F : Space n → Space n) (hF : ContDiffOn ℝ ∞ F U)
    (hfix : EqOn F id (U ∩ frontier Ω)) (hmap : MapsTo F (U ∩ Ω) Ω)
    (P : Space n) (hPU : P ∈ U) (hPe : P ∈ e.source)
    (hPfront : P ∈ frontier Ω) (hPi : e P i = 0) :
    ∃ (ell : Space n →L[ℝ] ℝ) (v w : Space n),
      ell v = 1 ∧ ell w = 0 ∧ w ≠ 0 ∧
      (∀ z : Space n, ell z = 0 → fderiv ℝ F P z = z) ∧
      0 ≤ ell (fderiv ℝ F P v) := by
  let De := fderiv ℝ e P
  let Di := fderiv ℝ e.symm (e P)
  let ell : Space n →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp De
  have hDL (z : Space n) : Di (De z) = z :=
    congrArg (fun L : Space n →L[ℝ] Space n ↦ L z)
      (openPartial_fderiv_inverse_product e he hei P hPe)
  have hDR (z : Space n) : De (Di z) = z := by
    have hh := openPartial_fderiv_inverse_product e.symm hei he (e P) (e.map_source hPe)
    rw [e.left_inv hPe] at hh
    exact congrArg (fun L : Space n →L[ℝ] Space n ↦ L z) hh
  let v : Space n := Di (CalderonN.axis i)
  have hv : ell v = 1 := by
    change (De (Di (CalderonN.axis i))) i = 1
    rw [hDR]
    simp [CalderonN.axis]
  obtain ⟨j,hji⟩ : ∃ j : Fin n, j ≠ i := by
    by_cases hi : i.val = 0
    · refine ⟨⟨1,by omega⟩, ?_⟩
      intro hj
      have hh := congrArg Fin.val hj
      change 1 = i.val at hh
      omega
    · refine ⟨⟨0,by omega⟩, ?_⟩
      intro hj
      have hh := congrArg Fin.val hj
      change 0 = i.val at hh
      omega
  let w : Space n := Di (CalderonN.axis j)
  have hw : ell w = 0 := by
    change (De (Di (CalderonN.axis j))) i = 0
    rw [hDR]
    simp [CalderonN.axis,hji,Ne.symm hji]
  have hwne : w ≠ 0 := by
    intro hz
    have hz' := hDR (CalderonN.axis j)
    change De w = CalderonN.axis j at hz'
    rw [hz,map_zero] at hz'
    have heq := congrArg (fun z : Space n ↦ z j) hz'
    simpa [CalderonN.axis] using heq
  have hFP : F P = P := hfix ⟨hPU,hPfront⟩
  have hFD : HasFDerivAt F (fderiv ℝ F P) P :=
    ((hF.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hPU)).hasFDerivAt
  have htan (z : Space n) (hz : ell z = 0) : fderiv ℝ F P z = z := by
    let line : ℝ → Space n := fun t ↦ e P + t • De z
    let c : ℝ → Space n := fun t ↦ e.symm (line t)
    have hline : HasDerivAt line (De z) 0 := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (De z)).const_add (e P)
    have hline0 : line 0 = e P := by simp [line]
    have hc0 : c 0 = P := by simp [c,line,e.left_inv hPe]
    have hc : HasDerivAt c z 0 := by
      have hDI : HasFDerivAt e.symm Di (line 0) := by
        simpa only [hline0,Di] using (hei.differentiable (by simp) (e P)).hasFDerivAt
      have hh := hDI.comp_hasDerivAt 0 hline
      change HasDerivAt c (Di (De z)) 0 at hh
      rwa [hDL] at hh
    have htarget : ∀ᶠ t in 𝓝 (0 : ℝ), line t ∈ e.target :=
      hline.continuousAt.eventually_mem (hline0.symm ▸ e.open_target.mem_nhds (e.map_source hPe))
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ U :=
      hc.continuousAt.eventually_mem (hc0.symm ▸ hU.mem_nhds hPU)
    have heq : (fun t ↦ F (c t)) =ᶠ[𝓝 (0 : ℝ)] c := by
      filter_upwards [htarget,hnear] with t htt htu
      apply hfix
      refine ⟨htu,inverse_chart_face_mem_frontier Ω e i hside (line t) ⟨htt,?_⟩⟩
      change (e P + t • De z) i = 0
      change (De z) i = 0 at hz
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,hPi,hz,mul_zero,add_zero]
    have hFD0 : HasFDerivAt F (fderiv ℝ F P) (c 0) := by simpa only [hc0] using hFD
    have hDcomp := hFD0.comp_hasDerivAt 0 hc
    exact (hDcomp.congr_of_eventuallyEq heq.symm).unique hc
  have hinward : 0 ≤ ell (fderiv ℝ F P v) := by
    let line : ℝ → Space n := fun t ↦ e P + t • CalderonN.axis i
    let c : ℝ → Space n := fun t ↦ e.symm (line t)
    let q : ℝ → ℝ := fun t ↦ e (F (c t)) i
    have hline : HasDerivAt line (CalderonN.axis i) 0 := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (CalderonN.axis i)).const_add (e P)
    have hline0 : line 0 = e P := by simp [line]
    have hc0 : c 0 = P := by simp [c,line,e.left_inv hPe]
    have hc : HasDerivAt c v 0 := by
      have hDI : HasFDerivAt e.symm Di (line 0) := by
        simpa only [hline0,Di] using (hei.differentiable (by simp) (e P)).hasFDerivAt
      have hh := hDI.comp_hasDerivAt 0 hline
      exact hh
    have hFD0 : HasFDerivAt F (fderiv ℝ F P) (c 0) := by simpa only [hc0] using hFD
    have hFc : HasDerivAt (fun t ↦ F (c t)) (fderiv ℝ F P v) 0 :=
      hFD0.comp_hasDerivAt 0 hc
    have hF0 : F (c 0) = P := by rw [hc0,hFP]
    have hEF := ((he.differentiable (by simp) P).hasFDerivAt)
    have hEF0 : HasFDerivAt e De (F (c 0)) := by simpa only [hF0,De] using hEF
    have hEFc := hEF0.comp_hasDerivAt 0 hFc
    have hq : HasDerivAt q (ell (fderiv ℝ F P v)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hEFc
    have hq0 : q 0 = 0 := by change e (F (c 0)) i = 0; rw [hF0,hPi]
    have htarget : ∀ᶠ t in 𝓝 (0 : ℝ), line t ∈ e.target :=
      hline.continuousAt.eventually_mem (hline0.symm ▸ e.open_target.mem_nhds (e.map_source hPe))
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ U :=
      hc.continuousAt.eventually_mem (hc0.symm ▸ hU.mem_nhds hPU)
    have hFcsource : ∀ᶠ t in 𝓝 (0 : ℝ), F (c t) ∈ e.source :=
      hFc.continuousAt.eventually_mem (hF0.symm ▸ e.open_source.mem_nhds hPe)
    have hpositive : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ q t := by
      filter_upwards [htarget.filter_mono nhdsWithin_le_nhds,
        hnear.filter_mono nhdsWithin_le_nhds,hFcsource.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with t htt htu htF htpos
      have htc : c t ∈ Ω := inverse_chart_positive_mapsTo Ω e i hside ⟨htt,?_⟩
      · exact le_of_lt ((hside (F (c t)) htF).mp (hmap ⟨htu,htc⟩))
      · change 0 < (e P + t • CalderonN.axis i) i
        simpa [CalderonN.axis,hPi] using htpos
    exact derivative_nonneg_of_positive_side q _ hq hq0 hpositive
  exact ⟨ell,v,w,hv,hw,hwne,htan,hinward⟩

end WeightedCalderon.ConductivityMetric

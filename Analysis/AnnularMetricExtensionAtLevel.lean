module
public import AnnularGreenTranslation
public import AnnularCheckedLocalExtension
/-! Checked annular metric continuation at ANY regular smooth level
contact, with actual translation of metrics, Green laws, harmonic
functions and Hessians. No continuation or normalization certificate
is an input. The regular-level data are to be constructed from the
actual physical boundary in the application.
Codex AI adapts pinned BSD-3-Clause
CalderonPatch.localMetricExtension_at_touchingBall (FrontierLocalExtension,
commit 606ebcb3305a1780744151f8455e6ab81243e8fc) to a genuine regular
level and the independently checked weaker annular Green interface. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric Filter CalderonN CalderonPatch
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem annular_metric_extension_at_regular_level (hn : 3 ≤ n)
    {Ω W V : Set (X n)} (hΩ : IsOpen Ω) (hW : IsOpen W) (hWΩ : W⊆Ω)
    (q : X n) (hV : IsOpen V) (hqV : q∈V) (hVΩ : V⊆Ω)
    (s : X n→ℝ) (hs : ContDiffOn ℝ ∞ s V)
    (hsq : s q=0) (hDs : fderiv ℝ s q≠0)
    (hNegative : {x∈V | s x<0}⊆W)
    {g1 g2 : MetricField n} (hg1 : SmoothMetric Ω g1) (hg2 : SmoothMetric Ω g2)
    (hChart1 : HarmonicCoordinates Ω g1) (hChart2 : HarmonicCoordinates Ω g2)
    {G1 G2 : X n×X n→ℝ}
    (hG1 : AnnularGreenGerm Ω g1 G1) (hG2 : AnnularGreenGerm Ω g2 G2)
    (hMetric : EqOn g1 g2 W) (hGreen : EqOn G1 G2 (OffDiagonal W))
    {k : ℕ} {u1 u2 : Fin k→X n→ℝ}
    (hu1 : ∀ a,Harmonic Ω g1 (u1 a)) (hu2 : ∀ a,Harmonic Ω g2 (u2 a))
    (hPairs : ∀ a,EqOn (u1 a) (u2 a) W)
    (hSpan : ∀ H : Mat n,
      H∈Submodule.span ℝ (range fun a => hessian (u1 a) q) ↔
        H.transpose=H ∧ ((g1 q)⁻¹*H).trace=0) :
    ∃ ρ : ℝ,0<ρ ∧ ball q ρ⊆Ω ∧ EqOn g1 g2 (ball q ρ) := by
  letI : NeZero n:=⟨by omega⟩
  let T : Set (X n):=(q+·) ⁻¹' Ω
  let S : Set (X n):=(q+·) ⁻¹' W
  let g1' : MetricField n:=fun x => g1 (q+x)
  let u1' : Fin k→X n→ℝ:=fun a x => u1 a (q+x)
  have hT : IsOpen T:=hΩ.preimage (continuous_const.add continuous_id)
  have hS : IsOpen S:=hW.preimage (continuous_const.add continuous_id)
  have hSide : ContainsSmoothSide T S := by
    refine ⟨(q+·) ⁻¹' V,(fun x => s (q+x)),
      hV.preimage (continuous_const.add continuous_id),?_,(fun _ hx => hVΩ hx),
      hs.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hx => hx),?_,?_,?_⟩
    · simpa only [mem_preimage,add_zero] using hqV
    · simpa only [add_zero] using hsq
    · simpa only [fderiv_comp_add_left,add_zero] using hDs
    · intro x hx
      exact hNegative hx
  have hGreen' : EqOn (fun p : X n×X n => G1 (q+p.1,q+p.2))
      (fun p => G2 (q+p.1,q+p.2)) (OffDiagonal S):=
    fun _ hp => hGreen ⟨hp.1,hp.2.1,fun h => hp.2.2 (add_left_cancel h)⟩
  have hSpan' : HessianSpanning g1' u1' := by
    simpa only [HessianSpanning,g1',u1',hessian_translate,add_zero] using hSpan
  obtain ⟨ρ,hρ,hρT,hEq⟩ := WeightedCalderon.GreenSource.localMetricExtension hn hT hS
    (fun _ hx => hWΩ hx) hSide
    (smoothMetric_translate hg1 q) (smoothMetric_translate hg2 q)
    (harmonicCoordinates_translate hΩ hChart1 q) (harmonicCoordinates_translate hΩ hChart2 q)
    (hG1.translate hΩ q) (hG2.translate hΩ q)
    (fun _ hx => hMetric hx) hGreen'
    (fun a => harmonic_translate (hu1 a) q) (fun a => harmonic_translate (hu2 a) q)
    (fun a _ hx => hPairs a hx) hSpan'
  have hShift {x : X n} (hx : x∈ball q ρ) : x-q∈ball (0 : X n) ρ := by
    simpa only [mem_ball,dist_eq_norm,sub_zero] using hx
  have hCancel (x : X n) : q+(x-q)=x:=by abel
  refine ⟨ρ,hρ,?_,?_⟩
  · intro x hx
    have ht : q+(x-q)∈Ω:=hρT (hShift hx)
    simpa only [hCancel] using ht
  · intro x hx
    have he : g1 (q+(x-q))=g2 (q+(x-q)):=hEq (hShift hx)
    simpa only [hCancel] using he

end WeightedCalderon.GreenSource

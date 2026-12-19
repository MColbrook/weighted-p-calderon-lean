module

public import CompactKernelHarmonicCoordinates
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Equality of actual second jets survives a genuine smooth coordinate
composition. This is proved from the actual first and second Frechet
derivatives and Mathlib's kernel-checked chain rule for CLM composition.
There is no supplied jet-transport or derivative-interchange certificate.
Reuses pinned BSD-3-Clause OpenAICalderon coordinate axes, Hessians and
actual scalar second-jet definitions. Author: Codex AI. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.GreenSource

open Filter Set TopologicalSpace
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {m : ℕ}
local notation "Y" => CalderonN.X (m+1)

theorem clm_eq_of_coordinate_axes {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (A B : Y →L[ℝ] E)
    (h : ∀ i, A (CalderonN.axis i) = B (CalderonN.axis i)) : A = B := by
  apply ContinuousLinearMap.ext
  intro v
  rw [← CalderonN.axis_sum_chart v,map_sum,map_sum]
  simp only [map_smul,h]

theorem hessian_eq_second_fderiv
    {U : Set Y} (hU : IsOpen U) {f : Y → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    {x : Y} (hx : x ∈ U) (i j : Fin (m+1)) :
    CalderonN.hessian f x i j =
      fderiv ℝ (fderiv ℝ f) x (CalderonN.axis i) (CalderonN.axis j) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)
  change fderiv ℝ (fun y => fderiv ℝ f y (CalderonN.axis j)) x
    (CalderonN.axis i) = _
  rw [fderiv_clm_apply hd (differentiableAt_const _),fderiv_const_apply,
    ContinuousLinearMap.comp_zero,zero_add]
  rfl

theorem smoothSecondJet_eq_iff_fderivs
    {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    {x : Y} (hxU : x ∈ U) (hxV : x ∈ V)
    {f k : Y → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hk : ContDiffOn ℝ ∞ k V) :
    CalderonPatch.smoothSecondJet hU hxU f hf =
        CalderonPatch.smoothSecondJet hV hxV k hk ↔
      f x = k x ∧ fderiv ℝ f x = fderiv ℝ k x ∧
        fderiv ℝ (fderiv ℝ f) x = fderiv ℝ (fderiv ℝ k) x := by
  constructor
  · intro h
    refine ⟨congrArg Prod.fst h,?_,?_⟩
    · apply clm_eq_of_coordinate_axes
      intro i
      exact congrArg (fun w : CalderonPatch.ScalarSecondJet (m+1) => w.2.1 i) h
    · apply clm_eq_of_coordinate_axes
      intro i
      apply clm_eq_of_coordinate_axes
      intro j
      rw [← hessian_eq_second_fderiv hU hf hxU i j,
        ← hessian_eq_second_fderiv hV hk hxV i j]
      exact congrArg
        (fun w : CalderonPatch.ScalarSecondJet (m+1) => w.2.2.val i j) h
  · rintro ⟨h0,h1,h2⟩
    refine Prod.ext h0 (Prod.ext (funext fun i => ?_) (Subtype.ext ?_))
    · change fderiv ℝ f x (CalderonN.axis i) = fderiv ℝ k x (CalderonN.axis i)
      rw [h1]
    · ext i j
      change CalderonN.hessian f x i j = CalderonN.hessian k x i j
      rw [hessian_eq_second_fderiv hU hf hxU i j,
        hessian_eq_second_fderiv hV hk hxV i j,h2]

theorem smoothSecondJet_comp_congr
    {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    {F : Y → Y} (hF : ContDiffOn ℝ ∞ F V) (hMap : MapsTo F V U)
    {f k : Y → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hk : ContDiffOn ℝ ∞ k U)
    {x : Y} (hx : x ∈ V)
    (hJet : CalderonPatch.smoothSecondJet hU (hMap hx) f hf =
      CalderonPatch.smoothSecondJet hU (hMap hx) k hk) :
    CalderonPatch.smoothSecondJet hV hx (f ∘ F) (hf.comp hF hMap) =
      CalderonPatch.smoothSecondJet hV hx (k ∘ F) (hk.comp hF hMap) := by
  obtain ⟨h0,h1,h2⟩ :=
    (smoothSecondJet_eq_iff_fderivs hU hU (hMap hx) (hMap hx) hf hk).mp hJet
  apply (smoothSecondJet_eq_iff_fderivs hV hV hx hx
    (hf.comp hF hMap) (hk.comp hF hMap)).mpr
  have hFD := (hF.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  have hfD := (hf.contDiffAt (hU.mem_nhds (hMap hx))).differentiableAt (by simp)
  have hkD := (hk.contDiffAt (hU.mem_nhds (hMap hx))).differentiableAt (by simp)
  have hFDD := ((hF.contDiffAt (hV.mem_nhds hx)).fderiv_right
    (m := ∞) (by simp)).differentiableAt (by simp)
  have hfDD := ((hf.contDiffAt (hU.mem_nhds (hMap hx))).fderiv_right
    (m := ∞) (by simp)).differentiableAt (by simp)
  have hkDD := ((hk.contDiffAt (hU.mem_nhds (hMap hx))).fderiv_right
    (m := ∞) (by simp)).differentiableAt (by simp)
  have hNear (w : Y → ℝ) (hw : ContDiffOn ℝ ∞ w U) :
      fderiv ℝ (w ∘ F) =ᶠ[𝓝 x]
        (fun y => (fderiv ℝ w (F y)).comp (fderiv ℝ F y)) := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact fderiv_comp y
      ((hw.contDiffAt (hU.mem_nhds (hMap hy))).differentiableAt (by simp))
      ((hF.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp))
  refine ⟨h0,?_,?_⟩
  · rw [fderiv_comp x hfD hFD,fderiv_comp x hkD hFD,h1]
  · have hDu := ((hfDD.hasFDerivAt.comp x hFD.hasFDerivAt).clm_comp
      hFDD.hasFDerivAt).fderiv
    have hDk := ((hkDD.hasFDerivAt.comp x hFD.hasFDerivAt).clm_comp
      hFDD.hasFDerivAt).fderiv
    calc
      _ = fderiv ℝ (fun y => (fderiv ℝ f (F y)).comp (fderiv ℝ F y)) x :=
        (hNear f hf).fderiv_eq
      _ = fderiv ℝ (fun y => (fderiv ℝ k (F y)).comp (fderiv ℝ F y)) x := by
        simp only [Function.comp_apply] at hDu hDk
        rw [hDu,hDk,h1,h2]
      _ = _ := (hNear k hk).fderiv_eq.symm

end WeightedCalderon.GreenSource
end

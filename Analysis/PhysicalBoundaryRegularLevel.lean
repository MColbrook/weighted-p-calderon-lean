module
public import GeometricBoundary
public import PairedSmoothCharts
/-! Actual exterior smooth-side geometry in any genuine smooth chart.
The regular level comes from the ORIGINAL source boundary definition,
and its nonzero derivative is proved using the actual local inverse
germ. The negative side is proved to lie outside the true closure.
Codex AI; pinned Mathlib chain rules and the
attributed source boundary/partial-homeomorphism foundations reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Filter TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => Space n

theorem exists_actual_exterior_regular_level_in_chart
    (D0 D : SmoothBoundedDomain n) (O : Opens E)
    (hExterior : (O : Set E)=(D.carrier : Set E)\closure (D0.carrier : Set E))
    (e : OpenPartialHomeomorph E E)
    (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (P : E) (hP : P∈frontier (D0.carrier : Set E)) (hPe : P∈e.source)
    (hPD : P∈D.carrier)
    {N : Set E} (hN : IsOpen N) (hPN : P∈N) :
    ∃ (V : Set E) (s : E→ℝ),IsOpen V ∧ e P∈V ∧ V⊆e.target ∧
      ContDiffOn ℝ ∞ s V ∧ s (e P)=0 ∧ fderiv ℝ s (e P)≠0 ∧
      {y∈V | s y<0}⊆e '' ((O : Set E)∩(N∩e.source)) := by
  obtain ⟨U,hPU,ρ,hρ,hρP,hReg,hSide⟩ := D0.smoothBoundary P hP
  let A : Set E:=(U : Set E)∩(N∩((D.carrier : Set E)∩e.source))
  let V : Set E:=e '' A
  let s : E→ℝ:=fun y => -ρ (e.symm y)
  have hA : IsOpen A:=U.isOpen.inter (hN.inter (D.carrier.isOpen.inter e.open_source))
  have hAe : A⊆e.source:=fun _ hx => hx.2.2.2
  have hPA : P∈A:=⟨hPU,hPN,hPD,hPe⟩
  have hV : IsOpen V:=e.isOpen_image_of_subset_source hA hAe
  have hqV : e P∈V:=⟨P,hPA,rfl⟩
  have hVT : V⊆e.target:=by
    rintro _ ⟨x,hx,rfl⟩
    exact e.map_source (hAe hx)
  have hInv {y : E} (hy : y∈V) : e.symm y∈A:=by
    obtain ⟨x,hx,rfl⟩:=hy
    simpa only [e.left_inv (hAe hx)] using hx
  have hs : ContDiffOn ℝ ∞ s V:=
    hρ.neg.comp (hei.mono hVT) (fun _ hy => (hInv hy).1)
  have hsP : s (e P)=0:=by simp only [s,e.left_inv hPe,hρP,neg_zero]
  have hρD : DifferentiableAt ℝ ρ P:=
    (hρ.contDiffAt (U.isOpen.mem_nhds hPU)).differentiableAt (by simp)
  have hρReg : fderiv ℝ ρ P≠0:=by
    simpa only [fderivWithin_of_isOpen U.isOpen hPU] using hReg
  have hsReg : fderiv ℝ s (e P)≠0:=by
    intro hz
    have hsD := (hs.contDiffAt (hV.mem_nhds hqV)).differentiableAt (by simp)
    have heD := (he.contDiffAt (e.open_source.mem_nhds hPe)).differentiableAt (by simp)
    have hGerm : (s ∘ e)=ᶠ[𝓝 P] -ρ:=by
      filter_upwards [e.open_source.mem_nhds hPe] with x hx
      simp only [Function.comp_apply,s,e.left_inv hx,Pi.neg_apply]
    have hd : HasFDerivAt (-ρ) (0 : E →L[ℝ] ℝ) P:=by
      simpa only [hz,ContinuousLinearMap.zero_comp] using
        (hsD.hasFDerivAt.comp P heD.hasFDerivAt).congr_of_eventuallyEq hGerm.symm
    have hzρ := hd.fderiv
    rw [fderiv_neg] at hzρ
    exact hρReg (neg_eq_zero.mp hzρ)
  refine ⟨V,s,hV,hqV,hVT,hs,hsP,hsReg,?_⟩
  intro y hy
  have hx:=hInv hy.1
  have hpos : 0<ρ (e.symm y):=neg_lt_zero.mp (show -ρ (e.symm y)<0 from hy.2)
  have hOut : e.symm y∉closure (D0.carrier : Set E):=by
    have hCont := hρ.continuousOn.continuousAt (U.isOpen.mem_nhds hx.1)
    have hPosNear : ∀ᶠ z in 𝓝 (e.symm y),0<ρ z:=
      hCont.eventually (isOpen_Ioi.mem_nhds hpos)
    have hNotNear : ∀ᶠ z in 𝓝 (e.symm y),z∉(D0.carrier : Set E):=by
      filter_upwards [U.isOpen.mem_nhds hx.1,hPosNear] with z hzU hzpos hzD
      have hzSide:=Set.ext_iff.mp hSide z
      have hzneg : ρ z<0:=(hzSide.mp ⟨hzU,hzD⟩).2
      linarith
    intro hcl
    exact (mem_closure_iff_frequently.mp hcl) hNotNear
  refine ⟨e.symm y,⟨?_,hx.2.1,hAe hx⟩,e.right_inv (hVT hy.1)⟩
  rw [hExterior]
  exact ⟨hx.2.2.1,hOut⟩

end WeightedCalderon.PhysicalExterior

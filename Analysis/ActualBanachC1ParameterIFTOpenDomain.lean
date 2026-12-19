module
public import ActualBanachParameterLineDerivative
public import Mathlib.Analysis.Calculus.ImplicitContDiff
/-! Genuine C1 parameter IFT inside ANY prescribed actual open graph room.
This abstract Banach lemma fixes all instances before closed Holder
source applications. The final source theorem proves its differentiability,
zero and invertibility premises; no solver branch is assumed. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {P V Y : Type*}
variable [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem actual_C1_parameter_IFT_with_open_graph_domain
    (f : P×V → Y) (p0 : P)
    (hF : ContDiffAt ℝ 1 f (p0,0)) (hZero : f (p0,0)=0)
    (hInv : (actualSecondVariableDerivative f (p0,0)).IsInvertible)
    (O : Set (P×V)) (hO : IsOpen O) (hBase : (p0,0)∈O) :
    ∃ (S : P → V) (W : Set P),
      IsOpen W ∧ p0∈W ∧ S p0=0 ∧ ContDiffOn ℝ 1 S W ∧
      ∀ c∈W,(c,S c)∈O ∧ f (c,S c)=0 := by
  have hInv' : ((fderiv ℝ f (p0,0)).comp (ContinuousLinearMap.inr ℝ P V)).IsInvertible :=
    hInv
  let S := hF.implicitFunction (by simp) hInv'
  have hS0 : S p0=0 := hF.implicitFunction_apply_self (by simp) hInv'
  have hSmooth : ContDiffAt ℝ 1 S p0 :=
    hF.contDiffAt_implicitFunction (by simp) hInv'
  have hGraph : Tendsto (fun c => (c,S c)) (𝓝 p0) (𝓝 (p0,(0 : V))) := by
    simpa only [hS0,id_eq] using
      (continuousAt_id.prodMk hSmooth.continuousAt).tendsto
  have hGraphO : ∀ᶠ c in 𝓝 p0,(c,S c)∈O :=
    hGraph.eventually (hO.mem_nhds hBase)
  have hZeroNear : ∀ᶠ c in 𝓝 p0,f (c,S c)=0 := by
    simpa only [hZero] using hF.eventually_apply_implicitFunction (by simp) hInv'
  obtain ⟨T,hT,hC1⟩ := hSmooth.contDiffOn (m := 1) (by simp) (by simp)
  have hAll : {c : P | c∈T ∧ (c,S c)∈O ∧ f (c,S c)=0}∈𝓝 p0 :=
    inter_mem hT (hGraphO.and hZeroNear)
  obtain ⟨W,hWT,hW,hpW⟩ := mem_nhds_iff.mp hAll
  exact ⟨S,W,hW,hpW,hS0,hC1.mono (fun c hc => (hWT hc).1),
    fun c hc => (hWT hc).2⟩

end WeightedCalderon.HolderBanach
end

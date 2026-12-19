module
public import AnnularGreenSmoothChart
public import Proof.CalderonN.AffineChart
public import Proof.CalderonPatch.ChartTranslation
/-! True translation covariance of the weaker annular Green law.
The Laplacian support avoidance is transported by the actual
homeomorphism, so no across-pole column integrability is required.
Adapted by Codex AI from pinned BSD-3-Clause
OpenAICalderon CalderonPatch.greenGerm_translate (ChartTranslation,
commit 606ebcb3305a1780744151f8455e6ab81243e8fc). Mathlib genuine
translation measure preservation and compact support calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter CalderonN CalderonPatch
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

theorem AnnularGreenGerm.translate {Ω : Set (X n)} (hΩ : IsOpen Ω)
    {g : MetricField n} {G : X n×X n→ℝ}
    (hG : AnnularGreenGerm Ω g G) (c : X n) :
    AnnularGreenGerm ((c+·) ⁻¹' Ω) (fun x => g (c+x))
      (fun p => G (c+p.1,c+p.2)) := by
  let A:=Homeomorph.addLeft c
  let e:=A.toMeasurableEquiv
  let T : Set (X n):=(c+·) ⁻¹' Ω
  have hmap : (volume : Measure (X n)).map e=volume:=
    map_add_left_eq_self volume c
  have hpair : MapsTo (fun p : X n×X n => (c+p.1,c+p.2))
      (OffDiagonal T) (OffDiagonal Ω):=
    fun _ hp => ⟨hp.1,hp.2.1,fun h => hp.2.2 (add_left_cancel h)⟩
  have hd : ContDiff ℝ ∞ (fun p : X n×X n => (c+p.1,c+p.2)):=
    (contDiff_const.add contDiff_fst).prodMk (contDiff_const.add contDiff_snd)
  refine ⟨hG.1.comp hd.contDiffOn hpair,fun _ hp => hG.2.1 _ (hpair hp),?_⟩
  intro y hy φ hφ hφc hφT hSep
  let ψ : X n→ℝ:=φ∘A.symm
  have hψ : ContDiff ℝ ∞ ψ:=hφ.comp (contDiff_const.add contDiff_id)
  have hψc : HasCompactSupport ψ:=hφc.comp_homeomorph A.symm
  have hψΩ : tsupport ψ⊆Ω := by
    rw [show ψ=φ∘A.symm from rfl,tsupport_comp_eq_preimage φ A.symm]
    intro z hz
    have hh : A (A.symm z)∈Ω:=hφT hz
    rwa [A.apply_symm_apply] at hh
  have hcomp : (fun x => ψ (c+x))=φ:=
    funext fun x => congrArg φ (A.symm_apply_apply x)
  have hL (x : X n) : laplace (fun z => g (c+z)) φ x=laplace g ψ (c+x) := by
    simpa only [hcomp] using laplace_translate g ψ c x
  have hSupport : tsupport (laplace (fun z => g (c+z)) φ)=
      A ⁻¹' tsupport (laplace g ψ) := by
    have hf : laplace (fun z => g (c+z)) φ=(laplace g ψ)∘A:=funext hL
    rw [hf,tsupport_comp_eq_preimage]
  have hSepOriginal : c+y∉tsupport (laplace g ψ) := by
    intro hh
    apply hSep
    rw [hSupport]
    exact hh
  let H (x : X n):=G (x,c+y)*(-laplace g ψ x)*Real.sqrt (g x).det
  have hI : (∫ x in T,H (c+x))=∫ x in Ω,H x := by
    have he:=(setIntegral_map_equiv (μ := (volume : Measure (X n))) e H Ω).symm
    rwa [hmap] at he
  change (∫ x in T,G (c+x,c+y)*(-laplace (fun z => g (c+z)) φ x)*
    Real.sqrt (g (c+x)).det)=φ y
  simp_rw [hL]
  exact hI.trans ((hG.2.2 (c+y) hy ψ hψ hψc hψΩ hSepOriginal).trans (congrFun hcomp y))

end WeightedCalderon.GreenSource

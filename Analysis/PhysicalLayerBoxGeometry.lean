module
public import PhysicalLayerCollarTube
public import Proof.CalderonPatch.BoundaryGreenBox

/-! A genuine compact normal box and one top-compatible smooth cutoff
from actual source openness. The entire closed tangential face stays in
the prescribed coefficient window. The same cutoff precedes every
compact amplitude support, frequency, profile order and wavelength.
Signed negative-height continuation is kept inside the actual chart.
No box/tube/parameter-domain certificate is an input. New Codex AI
Codex AI using attributed Mathlib finite Pi topology,
Euclidean coordinate continuity and smooth bump calculus. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set SobolevSpace
open WeightedCalderon.WeakProblem
open CalderonPatch.BoundaryLayer
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance physicalLayerBoxGeometryDim : NeZero (m+1) := ⟨by omega⟩

theorem exists_physical_layer_box_and_cutoff
    {O : Set (Space (m+1))} (hO : IsOpen O)
    {U : Set (Space m)} (hU : IsOpen U) (y₀ : Space m) (hy₀ : y₀∈U)
    (hq : signedLayerCoordinates (y₀,(0 : ℝ))∈O) :
    ∃ (l r : Fin (m+1) → ℝ) (η : ContDiffBump (0 : ℝ)) (V : Set (Space m)),
      l≤r ∧ l 0=0 ∧ η.rOut<r 0 ∧
      MapsTo (WithLp.toLp 2) (Icc l r) O ∧
      MapsTo (WithLp.toLp 2) (Icc (l ∘ Fin.succAbove 0) (r ∘ Fin.succAbove 0)) U ∧
      IsOpen V ∧ y₀∈V ∧ V⊆U ∧
      (∀ y∈V,∀ j : Fin m,l j.succ<y j ∧ y j<r j.succ) ∧
      ∀ K : Set (Space m),K⊆V →
        K ×ˢ Icc (-η.rOut) η.rOut ⊆ signedLayerCoordinates ⁻¹' O := by
  let R : Set (Space (m+1)) := O ∩ (fun z : Space (m+1) => (signedLayerCoordinates.symm z).1) ⁻¹' U
  have hR : IsOpen R := hO.inter (hU.preimage (continuous_fst.comp signedLayerCoordinates.symm.continuous))
  let q := signedLayerCoordinates (y₀,(0 : ℝ))
  have hqR : q∈R := ⟨hq,by simpa only [mem_preimage,q,signedLayerCoordinates.symm_apply_apply] using hy₀⟩
  have hOpen : IsOpen ((WithLp.toLp 2) ⁻¹' R) :=
    hR.preimage (PiLp.continuous_toLp 2 (fun _ : Fin (m+1) => ℝ))
  have hqPi : q.ofLp∈(WithLp.toLp 2) ⁻¹' R := by simpa only [mem_preimage,WithLp.toLp_ofLp] using hqR
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hOpen q.ofLp hqPi
  let t : ℝ := ε/2
  have ht : 0<t := by dsimp [t];positivity
  have hRect (y : Space m) (s : ℝ) (hy : ∀ j : Fin m,|y j-y₀ j|≤t) (hs : |s|≤t) :
      signedLayerCoordinates (y,s)∈R := by
    let z := signedLayerCoordinates (y,s)
    have hn : ‖z.ofLp-q.ofLp‖≤t := by
      apply (pi_norm_le_iff_of_nonneg ht.le).mpr
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Pi.sub_apply,z,q,signedLayerCoordinates_height,Real.norm_eq_abs,sub_zero] using hs
      · simpa only [Pi.sub_apply,z,q,signedLayerCoordinates_tangent,Real.norm_eq_abs] using hy j
    have hzB : z.ofLp∈Metric.ball q.ofLp ε := by
      rw [Metric.mem_ball,dist_eq_norm]
      exact hn.trans_lt (by dsimp [t];linarith)
    have hzR := hball hzB
    simpa only [mem_preimage,WithLp.toLp_ofLp,z] using hzR
  let l : Fin (m+1) → ℝ := Fin.cases 0 (fun j => y₀ j-t)
  let r : Fin (m+1) → ℝ := Fin.cases t (fun j => y₀ j+t)
  have hlr : l≤r := by
    intro i
    refine Fin.cases (by change (0 : ℝ)≤t;exact ht.le) (fun j => ?_) i
    change y₀ j-t≤y₀ j+t
    linarith
  have hClosed : MapsTo (WithLp.toLp 2) (Icc l r) R := by
    intro x hx
    let y : Space m := WithLp.toLp 2 (fun j : Fin m => x j.succ)
    have hy (j : Fin m) : |y j-y₀ j|≤t := by
      have ha := hx.1 j.succ
      have hb := hx.2 j.succ
      change y₀ j-t≤x j.succ at ha
      change x j.succ≤y₀ j+t at hb
      change |x j.succ-y₀ j|≤t
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hs : |x 0|≤t := by
      have ha := hx.1 0
      have hb := hx.2 0
      change (0 : ℝ)≤x 0 at ha
      change x 0≤t at hb
      rw [abs_of_nonneg ha]
      exact hb
    have hz := hRect y (x 0) hy hs
    have he : signedLayerCoordinates (y,x 0)=WithLp.toLp 2 x := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [signedLayerCoordinates_height]
      · rw [signedLayerCoordinates_tangent]
    rwa [he] at hz
  let V : Set (Space m) := {y | ∀ j : Fin m,y₀ j-t<y j ∧ y j<y₀ j+t}
  have hV : IsOpen V := by
    have hh : IsOpen (⋂ j : Fin m,{y : Space m | y₀ j-t<y j ∧ y j<y₀ j+t}) :=
      isOpen_iInter_of_finite (fun j => (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) j).continuous continuous_const))
    convert hh using 1
    ext y
    simp only [V,mem_ofPred_eq,mem_iInter]
  have hyV (y : Space m) (hy : y∈V) (j : Fin m) : |y j-y₀ j|≤t :=
    abs_le.mpr ⟨by have hh := (hy j).1;linarith,by have hh := (hy j).2;linarith⟩
  let η : ContDiffBump (0 : ℝ) := ⟨t/4,t/2,by positivity,by linarith⟩
  refine ⟨l,r,η,V,hlr,rfl,?_,fun x hx => (hClosed hx).1,?_,hV,?_,?_,?_,?_⟩
  · change t/2<t
    linarith
  · intro y hy
    have h0 : (0 : ℝ)∈Icc (l 0) (r 0) := ⟨by change (0 : ℝ)≤0;exact le_rfl,by change (0 : ℝ)≤t;exact ht.le⟩
    have hh := (hClosed (CalderonPatch.insertNth_mem_box 0 h0 hy)).2
    have he : (signedLayerCoordinates.symm (WithLp.toLp 2 (Fin.insertNth 0 (0 : ℝ) y))).1=
        (WithLp.toLp 2 y : Space m) := by
      ext j
      change (Fin.insertNth (0 : Fin (m+1)) (0 : ℝ) y : Fin (m+1) → ℝ) j.succ=y j
      rw [←Fin.succAbove_zero,Fin.insertNth_apply_succAbove]
    simpa only [mem_preimage,he] using hh
  · intro j
    constructor <;> linarith
  · intro y hy
    have hh := (hRect y 0 (hyV y hy) (by simpa only [abs_zero] using ht.le)).2
    simpa only [mem_preimage,signedLayerCoordinates.symm_apply_apply] using hh
  · intro y hy j
    exact hy j
  · intro K hKV z hz
    have hh : |z.2|≤t := by
      have hlow := hz.2.1
      have hup := hz.2.2
      change -(t/2)≤z.2 at hlow
      change z.2≤t/2 at hup
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    exact (hRect z.1 z.2 (hyV z.1 (hKV hz.1)) hh).1

end WeightedCalderon.GreenSource

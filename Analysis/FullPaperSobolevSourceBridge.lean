module
public import production_contract_full.SobolevVocabulary
public import WholeVectorObservations
public import LocalSemiclassicalHilbert
/-! Exact bridges for the concrete Mathlib-only weak jets and literal norms.
Pinned PDEAtlas weak-derivative graph and norm proofs retain their Apache 2.0
attribution. New statement/source identifications: Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open MeasureTheory Set
open scoped ENNReal Distributions Sobolev
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem coordinateWord_eq_native {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : List (Fin n)) (f : Space n → E) :
    coordinateWord w f = PDE.iteratedPartialDeriv w f := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change coordinatePartial i (coordinateWord w f) =
      PDE.partialDeriv i (PDE.iteratedPartialDeriv w f)
    rw [ih]
    rfl

theorem weakCoordinateDerivative_iff_native {n : ℕ} (Ω : Set (Space n))
    (w : List (Fin n)) (f g : Space n → ℝ) :
    HasWeakCoordinateDerivative Ω w f g ↔
      SobolevSpace.HasWeakDerivativeOn Ω w f g := by
  constructor
  · intro h
    refine ⟨h.locallyIntegrable_f,h.locallyIntegrable_g,?_⟩
    intro φ hφ
    simpa only [coordinateWord_eq_native] using h.integral_identity φ hφ
  · intro h
    refine ⟨h.locallyIntegrable_f,h.locallyIntegrable_g,?_⟩
    intro φ hφ
    simpa only [coordinateWord_eq_native] using h.integral_identity φ hφ

theorem isHkJet_iff_native {n k : ℕ} {Ω : Set (Space n)} (U : HkAmbient n k Ω) :
    IsHkJet U ↔ SobolevSpace.GraphSpace.IsWkpOn U := by
  constructor
  · intro h a
    exact (weakCoordinateDerivative_iff_native Ω (jetIndexWord a) _ _).mp (h a)
  · intro h a
    exact (weakCoordinateDerivative_iff_native Ω (jetIndexWord a) _ _).mpr (h a)

def toNativeHk {n k : ℕ} {Ω : Set (Space n)} (U : Hk n k Ω) :
    SobolevSpace.GraphSpace.WkpSpaceOn n k 2 Ω :=
  ⟨U.val, (isHkJet_iff_native U.val).mp U.property⟩

def ofNativeHk {n k : ℕ} {Ω : Set (Space n)}
    (U : SobolevSpace.GraphSpace.WkpSpaceOn n k 2 Ω) : Hk n k Ω :=
  ⟨U.val, (isHkJet_iff_native U.val).mpr U.property⟩

theorem ofNative_toNative_Hk {n k : ℕ} {Ω : Set (Space n)} (U : Hk n k Ω) :
    ofNativeHk (toNativeHk U) = U := by
  apply Subtype.ext
  rfl

theorem toNative_ofNative_Hk {n k : ℕ} {Ω : Set (Space n)}
    (U : SobolevSpace.GraphSpace.WkpSpaceOn n k 2 Ω) :
    toNativeHk (ofNativeHk U) = U := by
  apply Subtype.ext
  rfl

theorem hkBase_eq_native {n k : ℕ} {Ω : Set (Space n)} (U : Hk n k Ω) :
    hkBase U = SobolevSpace.GraphSpace.wkpBaseCoordinateCLM (toNativeHk U) := rfl

theorem hkNorm_eq_native {n k : ℕ} {Ω : Set (Space n)} (U : Hk n k Ω) :
    hkNorm U = ‖toNativeHk U‖ := rfl

theorem hkScaledNorm_eq_native {n k : ℕ} {Ω : Set (Space n)}
    (h : ℝ) (U : Hk n k Ω) :
    hkScaledNorm h U =
      WeightedCalderon.Friedrichs.localScaledHilbertNorm h (toNativeHk U) := by
  simp only [hkScaledNorm,WeightedCalderon.Friedrichs.localScaledHilbertNorm,
    SobolevSpace.GraphSpace.DerivIndex.toList_length]
  rfl

def toNativeVectorHk {n r k : ℕ} (U : VectorHk n r k univ) :
    WeightedCalderon.Nonlinear.WholeVectorHs n r k :=
  WithLp.toLp 2 (fun i => toNativeHk (U i))

def ofNativeVectorHk {n r k : ℕ}
    (U : WeightedCalderon.Nonlinear.WholeVectorHs n r k) : VectorHk n r k univ :=
  fun i => ofNativeHk (U.ofLp i)

theorem ofNative_toNative_VectorHk {n r k : ℕ} (U : VectorHk n r k univ) :
    ofNativeVectorHk (toNativeVectorHk U) = U := by
  funext i
  exact ofNative_toNative_Hk (U i)

theorem toNative_ofNative_VectorHk {n r k : ℕ}
    (U : WeightedCalderon.Nonlinear.WholeVectorHs n r k) :
    toNativeVectorHk (ofNativeVectorHk U) = U := by
  apply PiLp.ext
  intro i
  exact toNative_ofNative_Hk (U.ofLp i)

theorem vectorHkBase_eq_native {n r k : ℕ} (U : VectorHk n r k univ) :
    vectorHkBase U = WeightedCalderon.Nonlinear.wholeVectorBase (toNativeVectorHk U) := rfl

theorem vectorHkNorm_eq_native {n r k : ℕ} (U : VectorHk n r k univ) :
    vectorHkNorm U = ‖toNativeVectorHk U‖ := by
  rw [PiLp.norm_eq_of_L2]
  rfl

theorem vectorHkDistance_eq_native {n r k : ℕ} (U V : VectorHk n r k univ) :
    vectorHkDistance U V = ‖toNativeVectorHk U - toNativeVectorHk V‖ := by
  rw [PiLp.norm_eq_of_L2]
  rfl

end PalomarPaper

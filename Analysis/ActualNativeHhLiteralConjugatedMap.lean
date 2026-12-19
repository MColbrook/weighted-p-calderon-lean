module
public import ActualNativeHhLiteralConjugatedCorrection
/-! The literal native T_h and exact identification with the SAME
scaled-carrier map. This isolates only norm-model transport; no
different inverse or operator selection is introduced.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
open Set SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Friedrichs
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def actualNativeHhLiteralConjugatedMap
    {n k : ℕ} (O V : Set (ℝ^n)) (h : ℝ) [Fact (0<h)]
    (R : ActualLocalScaledSobolev (m:=k) O h →L[ℝ]
      ActualLocalScaledSobolev (m:=k+2) V h)
    (S : WkpSpaceOn n k 2 O →L[ℝ] WkpSpaceOn n k 2 O)
    (M : WkpSpaceOn n (k+2) 2 O →L[ℝ] WkpSpaceOn n (k+2) 2 O)
    (E : WkpSpaceOn n (k+2) 2 V →L[ℝ] WkpSpaceOn n (k+2) 2 O)
    (N : WkpSpaceOn n (k+2) 2 O → WkpSpaceOn n k 2 O)
    (F : WkpSpaceOn n k 2 O) (z : WkpSpaceOn n (k+2) 2 V) :
    WkpSpaceOn n (k+2) 2 V :=
  -(show WkpSpaceOn n (k+2) 2 V from
    R (show ActualLocalScaledSobolev (m:=k) O h from S (F+N (M (E z)))))

theorem actual_native_Hh_literal_conjugated_map_eq
    {n k : ℕ} (O V : Set (ℝ^n)) (h : ℝ) [Fact (0<h)]
    (R : ActualLocalScaledSobolev (m:=k) O h →L[ℝ]
      ActualLocalScaledSobolev (m:=k+2) V h)
    (S : WkpSpaceOn n k 2 O →L[ℝ] WkpSpaceOn n k 2 O)
    (M : WkpSpaceOn n (k+2) 2 O →L[ℝ] WkpSpaceOn n (k+2) 2 O)
    (E : WkpSpaceOn n (k+2) 2 V →L[ℝ] WkpSpaceOn n (k+2) 2 O)
    (N : WkpSpaceOn n (k+2) 2 O → WkpSpaceOn n k 2 O)
    (F : WkpSpaceOn n k 2 O)
    (SS : ActualLocalScaledSobolev (m:=k) O h →L[ℝ] ActualLocalScaledSobolev (m:=k) O h)
    (MM : ActualLocalScaledSobolev (m:=k+2) O h →L[ℝ] ActualLocalScaledSobolev (m:=k+2) O h)
    (EE : ActualLocalScaledSobolev (m:=k+2) V h →L[ℝ] ActualLocalScaledSobolev (m:=k+2) O h)
    (hSS : ∀ A : ActualLocalScaledSobolev (m:=k) O h,
      (show WkpSpaceOn n k 2 O from SS A)=S A)
    (hMM : ∀ A : ActualLocalScaledSobolev (m:=k+2) O h,
      (show WkpSpaceOn n (k+2) 2 O from MM A)=M A)
    (hEE : ∀ A : ActualLocalScaledSobolev (m:=k+2) V h,
      (show WkpSpaceOn n (k+2) 2 O from EE A)=E A)
    (z : ActualLocalScaledSobolev (m:=k+2) V h) :
    (show WkpSpaceOn n (k+2) 2 V from
      actualLiteralConjugatedCorrectionMap
        (X:=ActualLocalScaledSobolev (m:=k+2) V h)
        (Y:=ActualLocalScaledSobolev (m:=k) O h)
        (W:=ActualLocalScaledSobolev (m:=k+2) O h) R SS MM EE
        (fun A : ActualLocalScaledSobolev (m:=k+2) O h =>
          (show ActualLocalScaledSobolev (m:=k) O h from N A))
        (show ActualLocalScaledSobolev (m:=k) O h from F) z)=
      actualNativeHhLiteralConjugatedMap O V h R S M E N F z := by
  let NN : ActualLocalScaledSobolev (m:=k+2) O h →
      ActualLocalScaledSobolev (m:=k) O h := N
  let ff : ActualLocalScaledSobolev (m:=k) O h := F
  have he : EE z=(show ActualLocalScaledSobolev (m:=k+2) O h from E z) := hEE z
  have hm : MM (EE z)=(show ActualLocalScaledSobolev (m:=k+2) O h from M (E z)) :=
    (congrArg MM he).trans (hMM (show ActualLocalScaledSobolev (m:=k+2) O h from E z))
  have hx : ff+NN (MM (EE z))=
      (show ActualLocalScaledSobolev (m:=k) O h from F+N (M (E z))) :=
    congrArg (fun A : ActualLocalScaledSobolev (m:=k+2) O h => ff+NN A) hm
  have hs : SS (ff+NN (MM (EE z)))=
      (show ActualLocalScaledSobolev (m:=k) O h from S (F+N (M (E z)))) :=
    (congrArg SS hx).trans
      (hSS (show ActualLocalScaledSobolev (m:=k) O h from F+N (M (E z))))
  exact congrArg (fun A : ActualLocalScaledSobolev (m:=k) O h =>
    (show WkpSpaceOn n (k+2) 2 V from -R A)) hs

end WeightedCalderon.Nonlinear
end

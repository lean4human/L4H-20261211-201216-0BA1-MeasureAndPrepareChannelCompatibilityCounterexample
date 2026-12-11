import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder

def wishpool_target_prop : Prop :=
  let Choi (inputDim : ℕ) (output : Type) :=
    Matrix (Fin inputDim × output) (Fin inputDim × output) ℂ
  let IsChannel (inputDim : ℕ) (output : Type) [Fintype output] [DecidableEq output]
      (J : Choi inputDim output) : Prop :=
    J.PosSemidef ∧
      ∀ a b : Fin inputDim,
        (∑ c : output, J (a, c) (b, c)) = (if a = b then 1 else 0)
  let IsMeasurePrepare (inputDim : ℕ) (output : Type) [Fintype output]
      [DecidableEq output] (J : Choi inputDim output) : Prop :=
    ∃ (outcomes : ℕ) (effects : Fin outcomes → Matrix (Fin inputDim) (Fin inputDim) ℂ)
      (states : Fin outcomes → Matrix output output ℂ),
      (∀ i, (effects i).PosSemidef) ∧
      (∑ i, effects i) = 1 ∧
      (∀ i, (states i).PosSemidef ∧ Matrix.trace (states i) = 1) ∧
      (∀ (a b : Fin inputDim) (c d : output),
        J (a, c) (b, d) = ∑ i : Fin outcomes, effects i b a * states i c d)
  let IsJoint (x y₁ y₂ : ℕ) (J₁ : Choi x (Fin y₁)) (J₂ : Choi x (Fin y₂))
      (joint : Choi x (Fin y₁ × Fin y₂)) : Prop :=
    IsChannel x (Fin y₁ × Fin y₂) joint ∧
      (∀ (a b : Fin x) (c d : Fin y₁),
        (∑ e : Fin y₂, joint (a, (c, e)) (b, (d, e))) = J₁ (a, c) (b, d)) ∧
      (∀ (a b : Fin x) (c d : Fin y₂),
        (∑ e : Fin y₁, joint (a, (e, c)) (b, (e, d))) = J₂ (a, c) (b, d))
  ∃ (x y₁ y₂ : ℕ), 0 < x ∧ 0 < y₁ ∧ 0 < y₂ ∧
    ∃ (J₁ : Choi x (Fin y₁)) (J₂ : Choi x (Fin y₂)),
      IsChannel x (Fin y₁) J₁ ∧ IsMeasurePrepare x (Fin y₁) J₁ ∧
      IsChannel x (Fin y₂) J₂ ∧ IsMeasurePrepare x (Fin y₂) J₂ ∧
      (∃ joint, IsJoint x y₁ y₂ J₁ J₂ joint) ∧
      (∀ joint, IsJoint x y₁ y₂ J₁ J₂ joint →
        ¬ IsMeasurePrepare x (Fin y₁ × Fin y₂) joint)

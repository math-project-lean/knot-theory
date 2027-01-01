import K036DeepInput
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 300000

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

namespace Knot036.MixedSources

theorem fromCylinder
    (A : Type*) (B : Type*) (C : Type*) (D : Type*)
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C] [AddCommGroup D] [Module ℝ D]
    (Cf : A →ₗ[ℝ] C) (Cg : B →ₗ[ℝ] C) (Af : C →ₗ[ℝ] A) (Bg : C →ₗ[ℝ] B)
    (G : A →ₗ[ℝ] D) (F : B →ₗ[ℝ] D) (Gi : D →ₗ[ℝ] A) (Fi : D →ₗ[ℝ] B)
    (original_diagonal : ∀ a, Af (Cf a)+Gi (G a)=a)
    (caps_diagonal : ∀ b, Bg (Cg b)+Fi (F b)=b)
    (compact_diagonal : ∀ c, Cf (Af c)+Cg (Bg c)=c)
    (cylinders_diagonal : ∀ s, G (Gi s)+F (Fi s)=s)
    (caps_from_original : ∀ a, Bg (Cf a)=Fi (G a))
    (original_from_caps : ∀ b, Af (Cg b)=Gi (F b))
    (s : D) : Cf (Gi s)=Cg (Fi s) := by
  let left := Gi s
  let right := Fi s
  have hD := cylinders_diagonal s
  have hCA := ((Gi).map_add (G left) (F right)).symm.trans
    (congrArg (fun v : D => Gi v) hD)
  have hCB := ((Fi).map_add (G left) (F right)).symm.trans
    (congrArg (fun v : D => Fi v) hD)
  have hA := original_diagonal left
  have hB := caps_diagonal right
  have hAeq : Af (Cf left)=Gi (F right) :=
    add_right_cancel (hA.trans (hCA.symm.trans (add_comm _ _)))
  have hBeq : Fi (G left)=Bg (Cg right) := add_right_cancel (hCB.trans hB.symm)
  have hReadA := hAeq.trans
    (original_from_caps right).symm
  have hReadB := (caps_from_original left).trans hBeq
  have hLeft := compact_diagonal (Cf left)
  have hRight := compact_diagonal (Cg right)
  exact hLeft.symm.trans
    ((congrArg₂ (fun a : A => fun b : B => Cf a+Cg b) hReadA hReadB).trans hRight)

theorem fromCompact
    (A : Type*) (B : Type*) (C : Type*) (D : Type*)
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C] [AddCommGroup D] [Module ℝ D]
    (Cf : A →ₗ[ℝ] C) (Cg : B →ₗ[ℝ] C) (Af : C →ₗ[ℝ] A) (Bg : C →ₗ[ℝ] B)
    (G : A →ₗ[ℝ] D) (F : B →ₗ[ℝ] D) (Gi : D →ₗ[ℝ] A) (Fi : D →ₗ[ℝ] B)
    (original_diagonal : ∀ a, Af (Cf a)+Gi (G a)=a)
    (caps_diagonal : ∀ b, Bg (Cg b)+Fi (F b)=b)
    (compact_diagonal : ∀ c, Cf (Af c)+Cg (Bg c)=c)
    (cylinders_diagonal : ∀ s, G (Gi s)+F (Fi s)=s)
    (caps_from_original : ∀ a, Bg (Cf a)=Fi (G a))
    (original_from_caps : ∀ b, Af (Cg b)=Gi (F b))
    (c : C) : G (Af c)=F (Bg c) := by
  let left := Af c
  let right := Bg c
  have hC := compact_diagonal c
  have hCA := ((Af).map_add (Cf left) (Cg right)).symm.trans
    (congrArg (fun v : C => Af v) hC)
  have hCB := ((Bg).map_add (Cf left) (Cg right)).symm.trans
    (congrArg (fun v : C => Bg v) hC)
  have hA := original_diagonal left
  have hB := caps_diagonal right
  have hAeq : Gi (G left)=Af (Cg right) := add_left_cancel (hA.trans hCA.symm)
  have hBeq : Bg (Cf left)=Fi (F right) :=
    add_right_cancel (hCB.trans (hB.symm.trans (add_comm _ _)))
  have hReadA := hAeq.trans
    (original_from_caps right)
  have hReadB :=
    (caps_from_original left).symm.trans hBeq
  have hLeft := cylinders_diagonal (G left)
  have hRight := cylinders_diagonal (F right)
  exact hLeft.symm.trans
    ((congrArg₂ (fun a : A => fun b : B => (show D from G a)+(show D from F b)) hReadA hReadB).trans hRight)

end Knot036.MixedSources


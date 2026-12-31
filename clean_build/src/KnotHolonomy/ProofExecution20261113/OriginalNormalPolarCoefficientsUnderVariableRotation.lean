import KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrame

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalPolarCoefficientsUnderVariableRotation

-- Project a four-dimensional derivative before doing any scalar algebra.
private theorem componentDerivative {x : Model 4} {f : Model 4 → Model 4}
    (hf : DifferentiableAt ℝ f x) (i : Fin 4) :
    DifferentiableAt ℝ (fun y => f y i) x ∧
    ∀ w : Model 4, fderiv ℝ (fun y => f y i) x w = fderiv ℝ f x w i := by
  let P : Model 4 →L[ℝ] ℝ := EuclideanSpace.proj i
  have h : HasFDerivAt (fun y => f y i) (P.comp (fderiv ℝ f x)) x :=
    P.hasFDerivAt.comp x hf.hasFDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  intro w
  exact DFunLike.congr_fun h.fderiv w

private theorem squareSumRotation {a b c d u v : ℝ}
    (h : u ^ 2 + v ^ 2 = 1)
    (hc : c = u * a - v * b) (hd : d = v * a + u * b) :
    c ^ 2 + d ^ 2 = a ^ 2 + b ^ 2 := by
  calc
    c ^ 2 + d ^ 2 = (u ^ 2 + v ^ 2) * (a ^ 2 + b ^ 2) := by
      rw [hc, hd]
      ring
    _ = a ^ 2 + b ^ 2 := by rw [h, one_mul]

-- Use the square of the radius. This calculation is valid at the
-- origin of a normal plane, where the square root has no derivative.
private theorem squareSumDerivative {x : Model 4} {a b : Model 4 → ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (w : Model 4) :
    fderiv ℝ (fun y => a y ^ 2 + b y ^ 2) x w =
      2 * (a x * fderiv ℝ a x w + b x * fderiv ℝ b x w) := by
  simp only [pow_two]
  have haa : DifferentiableAt ℝ (fun y => a y * a y) x := ha.mul ha
  have hbb : DifferentiableAt ℝ (fun y => b y * b y) x := hb.mul hb
  rw [fderiv_fun_add haa hbb, fderiv_fun_mul ha ha,
    fderiv_fun_mul hb hb]
  simp only [add_apply, smul_apply,
    smul_eq_mul]
  ring

private theorem normalSquareDerivative {x : Model 4} {f : Model 4 → Model 4}
    (hf : DifferentiableAt ℝ f x) (w : Model 4) :
    fderiv ℝ (fun y => f y 2 ^ 2 + f y 3 ^ 2) x w =
      2 * (f x 2 * fderiv ℝ f x w 2 + f x 3 * fderiv ℝ f x w 3) := by
  obtain ⟨h₂, h₂'⟩ := componentDerivative hf 2
  obtain ⟨h₃, h₃'⟩ := componentDerivative hf 3
  rw [squareSumDerivative h₂ h₃ w, h₂' w, h₃' w]

-- Equality of the squared radii as germs supplies both the radius
-- itself and the entire radial numerator by one differentiation.
private theorem radialFromSquareGerm {x : Model 4} {f g : Model 4 → Model 4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (he : (fun y => f y 2 ^ 2 + f y 3 ^ 2) =ᶠ[𝓝 x]
      (fun y => g y 2 ^ 2 + g y 3 ^ 2)) :
    ASDGeometry.normalRadius (f x) = ASDGeometry.normalRadius (g x) ∧
    ∀ w : Model 4,
      ASDGeometry.radialCoefficient (f x) (fderiv ℝ f x w) =
        ASDGeometry.radialCoefficient (g x) (fderiv ℝ g x w) := by
  have hr : ASDGeometry.normalRadius (f x) = ASDGeometry.normalRadius (g x) :=
    congrArg Real.sqrt he.eq_of_nhds
  refine ⟨hr, ?_⟩
  intro w
  have h : 2 * (f x 2 * fderiv ℝ f x w 2 + f x 3 * fderiv ℝ f x w 3) =
      2 * (g x 2 * fderiv ℝ g x w 2 + g x 3 * fderiv ℝ g x w 3) := by
    rw [← normalSquareDerivative hf w, ← normalSquareDerivative hg w, he.fderiv_eq]
  have hn := mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h
  unfold ASDGeometry.radialCoefficient
  rw [hn, hr]

-- Differentiate the two rows of the rotation using the actual scalar
-- components of the two maps. Terms with du and dv are kept separate.
private theorem firstComponent {x : Model 4} {f g : Model 4 → Model 4}
    {u v : Model 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (he : (fun y => f y 2) =ᶠ[𝓝 x] (fun y => u y * g y 2 - v y * g y 3))
    (w : Model 4) :
    fderiv ℝ f x w 2 =
      (u x * fderiv ℝ g x w 2 + g x 2 * fderiv ℝ u x w) -
      (v x * fderiv ℝ g x w 3 + g x 3 * fderiv ℝ v x w) := by
  obtain ⟨h₂, h₂'⟩ := componentDerivative hg 2
  obtain ⟨h₃, h₃'⟩ := componentDerivative hg 3
  have hL : DifferentiableAt ℝ (fun y => u y * g y 2) x := hu.mul h₂
  have hR : DifferentiableAt ℝ (fun y => v y * g y 3) x := hv.mul h₃
  rw [← (componentDerivative hf 2).2 w, he.fderiv_eq,
    fderiv_fun_sub hL hR,
    fderiv_fun_mul hu h₂, fderiv_fun_mul hv h₃]
  simp only [sub_apply, add_apply,
    smul_apply, smul_eq_mul, h₂' w, h₃' w]

private theorem secondComponent {x : Model 4} {f g : Model 4 → Model 4}
    {u v : Model 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (he : (fun y => f y 3) =ᶠ[𝓝 x] (fun y => v y * g y 2 + u y * g y 3))
    (w : Model 4) :
    fderiv ℝ f x w 3 =
      (v x * fderiv ℝ g x w 2 + g x 2 * fderiv ℝ v x w) +
      (u x * fderiv ℝ g x w 3 + g x 3 * fderiv ℝ u x w) := by
  obtain ⟨h₂, h₂'⟩ := componentDerivative hg 2
  obtain ⟨h₃, h₃'⟩ := componentDerivative hg 3
  have hL : DifferentiableAt ℝ (fun y => v y * g y 2) x := hv.mul h₂
  have hR : DifferentiableAt ℝ (fun y => u y * g y 3) x := hu.mul h₃
  rw [← (componentDerivative hf 3).2 w, he.fderiv_eq,
    fderiv_fun_add hL hR,
    fderiv_fun_mul hv h₂, fderiv_fun_mul hu h₃]
  simp only [add_apply, smul_apply,
    smul_eq_mul, h₂' w, h₃' w]

-- The determinant splits into the old determinant and the oriented
-- velocity of the moving frame times the squared normal radius.
private theorem determinantRotation (a b c d u v da db dc dd du dv : ℝ)
    (huv : u ^ 2 + v ^ 2 = 1)
    (hc : c = u * a - v * b) (hd : d = v * a + u * b)
    (hdc : dc = (u * da + a * du) - (v * db + b * dv))
    (hdd : dd = (v * da + a * dv) + (u * db + b * du)) :
    c * dd - d * dc = a * db - b * da + (u * dv - v * du) * (a ^ 2 + b ^ 2) := by
  calc
    c * dd - d * dc =
        (u ^ 2 + v ^ 2) * (a * db - b * da) +
        (u * dv - v * du) * (a ^ 2 + b ^ 2) := by
          rw [hc, hd, hdc, hdd]
          ring
    _ = a * db - b * da + (u * dv - v * du) * (a ^ 2 + b ^ 2) := by
          rw [huv, one_mul]

-- Divide only here. The hypothesis excludes exactly the axis in the
-- source chart, and the denominators in the two charts are equal.
private theorem angularFromDeterminant (z y dz dy : Model 4) (u v du dv : ℝ)
    (hs : z 2 ^ 2 + z 3 ^ 2 = y 2 ^ 2 + y 3 ^ 2)
    (hdet : z 2 * dz 3 - z 3 * dz 2 =
      y 2 * dy 3 - y 3 * dy 2 + (u * dv - v * du) * (y 2 ^ 2 + y 3 ^ 2))
    (hy : ¬ (y 2 = 0 ∧ y 3 = 0)) :
    ASDGeometry.angularCoefficient z dz =
      ASDGeometry.angularCoefficient y dy + u * dv - v * du := by
  have hn : y 2 ^ 2 + y 3 ^ 2 ≠ 0 := fun h => hy (sq_add_sq_eq_zero.mp h)
  unfold ASDGeometry.angularCoefficient
  rw [hs, hdet, add_div, mul_div_cancel_right₀ _ hn, add_sub_assoc]

private theorem angularFromGerms {x : Model 4} {f g : Model 4 → Model 4}
    {u v : Model 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hn : u x ^ 2 + v x ^ 2 = 1)
    (hs : f x 2 ^ 2 + f x 3 ^ 2 = g x 2 ^ 2 + g x 3 ^ 2)
    (h₂ : (fun y => f y 2) =ᶠ[𝓝 x] (fun y => u y * g y 2 - v y * g y 3))
    (h₃ : (fun y => f y 3) =ᶠ[𝓝 x] (fun y => v y * g y 2 + u y * g y 3))
    (w : Model 4) (haxis : ¬ (g x 2 = 0 ∧ g x 3 = 0)) :
    ASDGeometry.angularCoefficient (f x) (fderiv ℝ f x w) =
      ASDGeometry.angularCoefficient (g x) (fderiv ℝ g x w) +
        u x * fderiv ℝ v x w - v x * fderiv ℝ u x w := by
  have hd₂ := firstComponent hf hg hu hv h₂ w
  have hd₃ := secondComponent hf hg hu hv h₃ w
  have hdet := determinantRotation
    (g x 2) (g x 3) (f x 2) (f x 3) (u x) (v x)
    (fderiv ℝ g x w 2) (fderiv ℝ g x w 3)
    (fderiv ℝ f x w 2) (fderiv ℝ f x w 3)
    (fderiv ℝ u x w) (fderiv ℝ v x w)
    hn h₂.eq_of_nhds h₃.eq_of_nhds hd₂ hd₃
  exact angularFromDeterminant (f x) (g x)
    (fderiv ℝ f x w) (fderiv ℝ g x w)
    (u x) (v x) (fderiv ℝ u x w) (fderiv ℝ v x w)
    hs hdet haxis

-- Variable rotations need only be specified on a neighborhood, and
-- there is no differentiability assumption away from the marked point.
theorem normalPolarCoefficients :
∀ (x : Model 4) (f g : Model 4 → Model 4) (u v : Model 4 → ℝ),
    DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
    DifferentiableAt ℝ u x → DifferentiableAt ℝ v x →
    (∀ᶠ y in 𝓝 x, u y ^ 2 + v y ^ 2 = 1 ∧
      f y 2 = u y * g y 2 - v y * g y 3 ∧
      f y 3 = v y * g y 2 + u y * g y 3) →
    ASDGeometry.normalRadius (f x) = ASDGeometry.normalRadius (g x) ∧
    ∀ w : Model 4,
      ASDGeometry.radialCoefficient (f x) (fderiv ℝ f x w) =
        ASDGeometry.radialCoefficient (g x) (fderiv ℝ g x w) ∧
      (¬ ((g x) 2 = 0 ∧ (g x) 3 = 0) →
        ASDGeometry.angularCoefficient (f x) (fderiv ℝ f x w) =
          ASDGeometry.angularCoefficient (g x) (fderiv ℝ g x w) +
            u x * fderiv ℝ v x w - v x * fderiv ℝ u x w) := by
  intro x f g u v hf hg hu hv h
  have hs : (fun y => f y 2 ^ 2 + f y 3 ^ 2) =ᶠ[𝓝 x]
      (fun y => g y 2 ^ 2 + g y 3 ^ 2) := by
    filter_upwards [h] with y hy
    exact squareSumRotation hy.1 hy.2.1 hy.2.2
  obtain ⟨hr, hrad⟩ := radialFromSquareGerm hf hg hs
  refine ⟨hr, ?_⟩
  intro w
  refine ⟨hrad w, ?_⟩
  have h₂ : (fun y => f y 2) =ᶠ[𝓝 x] (fun y => u y * g y 2 - v y * g y 3) :=
    h.mono fun _ hy => hy.2.1
  have h₃ : (fun y => f y 3) =ᶠ[𝓝 x] (fun y => v y * g y 2 + u y * g y 3) :=
    h.mono fun _ hy => hy.2.2
  exact angularFromGerms hf hg hu hv h.self_of_nhds.1 hs.eq_of_nhds h₂ h₃ w

private theorem checkedExpected :
  ∀ (x : Model 4) (f g : Model 4 → Model 4) (u v : Model 4 → ℝ),
    DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
    DifferentiableAt ℝ u x → DifferentiableAt ℝ v x →
    (∀ᶠ y in 𝓝 x, u y ^ 2 + v y ^ 2 = 1 ∧
      f y 2 = u y * g y 2 - v y * g y 3 ∧
      f y 3 = v y * g y 2 + u y * g y 3) →
    ASDGeometry.normalRadius (f x) = ASDGeometry.normalRadius (g x) ∧
    ∀ w : Model 4,
      ASDGeometry.radialCoefficient (f x) (fderiv ℝ f x w) =
        ASDGeometry.radialCoefficient (g x) (fderiv ℝ g x w) ∧
      (¬ ((g x) 2 = 0 ∧ (g x) 3 = 0) →
        ASDGeometry.angularCoefficient (f x) (fderiv ℝ f x w) =
          ASDGeometry.angularCoefficient (g x) (fderiv ℝ g x w) +
            u x * fderiv ℝ v x w - v x * fderiv ℝ u x w) := normalPolarCoefficients

end KnotHolonomy.ProofExecution20261113.OriginalNormalPolarCoefficientsUnderVariableRotation

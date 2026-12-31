import KnotHolonomy.ProofExecution20261113.S4NativeSpinConnection
import KnotHolonomy.ProofExecution20261113.S4NativeChartCurvature
import KnotHolonomy.ProofExecution20261113.S4ChiralCurvatureSelector
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Matrix.Normed

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Bundle Manifold Topology Filter Module
open scoped BigOperators InnerProductSpace Manifold Matrix ComplexConjugate ContDiff Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection

abbrev E4 := KnotHolonomy.ProofExecution20261113.S4StereographicMetric.E4
abbrev E5 := KnotHolonomy.ProofExecution20261113.S4StereographicMetric.E5
abbrev S4 := KnotHolonomy.ProofExecution20261113.S4StereographicMetric.S4
abbrev H4 := KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.H4
abbrev Mat4 := KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.M
abbrev NativeVectorField := (p : S4) → TangentSpace (𝓡 4) p
abbrev SmoothField := ContMDiffSection (𝓡 4) E4 ∞ (TangentSpace (𝓡 4) : S4 → Type)
abbrev FieldMDiffAt (V : NativeVectorField) (p : S4) : Prop := MDifferentiableAt (𝓡 4) (𝓡 4).tangent (fun (q : S4) => Bundle.TotalSpace.mk' E4 q (V q)) p
abbrev OrthogonalTangent (p : S4) := (ℝ ∙ (p : E5))ᗮ
abbrev ambientField (V : NativeVectorField) : S4 → E5 := fun (p : S4) => KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation.ambientColumn p (V p)
abbrev roundInner := KnotHolonomy.ProofExecution20261113.S4StereographicMetric.roundInner

local instance : ChartedSpace Mat4 Mat4 := chartedSpaceSelf Mat4

-- Draft only: each fail marks an unimplemented proof or constructor obligation.
private def ambientToOrthogonal (p : S4) : TangentSpace (𝓡 4) p →ₗ[ℝ] OrthogonalTangent p :=
  (mvfderiv (𝓡 4) ((↑) : S4 → E5) p).toLinearMap.codRestrict (OrthogonalTangent p) (by
    intro v
    change (mvfderiv (𝓡 4) ((↑) : S4 → E5) p) v ∈ (ℝ ∙ (p : E5))ᗮ
    rw [← range_mvfderiv_subtypeVal (n := 4) p]
    exact ⟨v, rfl⟩)

private theorem ambient_to_orthogonal_bijective (p : S4) : Function.Bijective (ambientToOrthogonal p) := by
  constructor
  · intro v w h
    apply injective_mvfderiv_subtypeVal_sphere (n := 4) p
    exact congrArg Subtype.val h
  · intro w
    have hw : (w : E5) ∈ (mvfderiv (𝓡 4) ((↑) : S4 → E5) p).range := by
      rw [range_mvfderiv_subtypeVal (n := 4) p]
      exact w.property
    obtain ⟨v, hv⟩ := hw
    refine ⟨v, ?_⟩
    apply Subtype.ext
    exact hv

def ambientTangentEquiv (p : S4) : TangentSpace (𝓡 4) p ≃ₗ[ℝ] OrthogonalTangent p :=
  LinearEquiv.ofBijective (ambientToOrthogonal p) (ambient_to_orthogonal_bijective p)

private def ambientOrthogonalProjection (p : S4) : E5 →ₗ[ℝ] OrthogonalTangent p where
  toFun z := ⟨z - (inner ℝ (p : E5) z) • (p : E5), by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    have hp : ‖(p : E5)‖ = 1 := norm_eq_of_mem_sphere p
    simp [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_mul_norm, hp]⟩
  map_add' z w := by
    apply Subtype.ext
    simp [inner_add_right, add_smul, sub_add_sub_comm]
  map_smul' r z := by
    apply Subtype.ext
    simp [inner_smul_right, smul_sub, smul_smul]

def tangentProjection (p : S4) : E5 →L[ℝ] TangentSpace (𝓡 4) p :=
  (((ambientTangentEquiv p).symm.toLinearMap).comp (ambientOrthogonalProjection p)).toContinuousLinearMap

private theorem ambient_column_projection (p : S4) (z : E5) :
    KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation.ambientColumn p
      (tangentProjection p z) = z - (inner ℝ (p : E5) z) • (p : E5) := by
  change ((ambientTangentEquiv p) (tangentProjection p z) : E5) = _
  simp [tangentProjection, ambientOrthogonalProjection]

private theorem projection_ambient_column (p : S4) (v : TangentSpace (𝓡 4) p) :
    tangentProjection p (KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation.ambientColumn p v) = v := by
  apply (ambientTangentEquiv p).injective
  apply Subtype.ext
  change KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation.ambientColumn p
    (tangentProjection p (KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation.ambientColumn p v)) =
      KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation.ambientColumn p v
  rw [ambient_column_projection]
  have hv : inner ℝ (p : E5)
      (KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation.ambientColumn p v) = 0 := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    exact (ambientTangentEquiv p v).property
  simp [hv]

private theorem ambientField_mdiff (V : NativeVectorField) (p : S4)
    (hV : FieldMDiffAt V p) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, E5) (ambientField V) p := by
  have hi : ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞ ((↑) : S4 → E5) :=
    contMDiff_coe_sphere
  have ht : ContMDiff (𝓡 4).tangent (𝓘(ℝ, E5)).tangent ∞
      (tangentMap (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5)) :=
    hi.contMDiff_tangentMap (by simp)
  have hs : ContMDiff (𝓘(ℝ, E5)).tangent 𝓘(ℝ, E5) ∞
      (fun (z : TangentBundle 𝓘(ℝ, E5) E5) => z.2) :=
    contMDiff_snd_tangentBundle_modelSpace E5 𝓘(ℝ, E5)
  have h := (hs.mdifferentiableAt (by simp)).comp p
    ((ht.mdifferentiableAt (by simp)).comp p hV)
  have heq :
      (fun q : S4 =>
        (tangentMap (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5)
          (Bundle.TotalSpace.mk' E4 q (V q))).2) = ambientField V := by
    funext q
    rfl
  simpa only [Function.comp_def, heq] using h

private theorem mvfderiv_inner_real (A B : S4 → E5) (p : S4)
    (u : TangentSpace (𝓡 4) p)
    (hA : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E5) A p)
    (hB : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E5) B p) :
    mvfderiv (𝓡 4) (fun q => inner ℝ (A q) (B q)) p u =
      inner ℝ (mvfderiv (𝓡 4) A p u) (B p) +
      inner ℝ (A p) (mvfderiv (𝓡 4) B p u) := by
  let dA : TangentSpace (𝓡 4) p →L[ℝ] E5 :=
    (NormedSpace.fromTangentSpace (A p)).toContinuousLinearMap ∘L
      mfderiv (𝓡 4) 𝓘(ℝ, E5) A p
  let dB : TangentSpace (𝓡 4) p →L[ℝ] E5 :=
    (NormedSpace.fromTangentSpace (B p)).toContinuousLinearMap ∘L
      mfderiv (𝓡 4) 𝓘(ℝ, E5) B p
  have hAF := hA.hasMFDerivAt
  have hBF := hB.hasMFDerivAt
  have hp : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ)
      (fun q => inner ℝ (A q) (B q)) p
      ((NormedSpace.fromTangentSpace (inner ℝ (A p) (B p))).symm.toContinuousLinearMap ∘L
        ((fderivInnerCLM ℝ (A p, B p)).comp (dA.prod dB))) := by
    exact ⟨hAF.1.inner hBF.1, by simpa [dA, dB] using! hAF.2.inner ℝ hBF.2⟩
  have he := congrArg (fun d => NormedSpace.fromTangentSpace (inner ℝ (A p) (B p)) (d u)) hp.mfderiv
  simpa [mvfderiv, dA, dB, add_comm] using he

private theorem ambientField_add (V W : NativeVectorField) :
    ambientField (V + W) = ambientField V + ambientField W := by
  funext p
  simp [ambientField, S4OutwardNativeOrientation.ambientColumn]

private theorem ambientField_smul (f : S4 → ℝ) (V : NativeVectorField) :
    ambientField (f • V) = f • ambientField V := by
  funext p
  simp [ambientField, S4OutwardNativeOrientation.ambientColumn]

private theorem projected_isCovariantDerivativeOn :
    IsCovariantDerivativeOn E4 (fun (V : NativeVectorField) (p : S4) =>
      tangentProjection p ∘L mvfderiv (𝓡 4) (ambientField V) p) Set.univ := by
  constructor
  · intro V W p hV hW hp
    rw [ambientField_add, mvfderiv_add (ambientField_mdiff V p hV) (ambientField_mdiff W p hW)]
    ext u
    simp
  · intro V f p hV hf hp
    rw [ambientField_smul, mvfderiv_smul hf (ambientField_mdiff V p hV)]
    ext u
    simp [projection_ambient_column]

def projectedConnection : CovariantDerivative (𝓡 4) E4 (TangentSpace (𝓡 4) : S4 → Type) where
  toFun := fun (V : NativeVectorField) (p : S4) =>
    tangentProjection p ∘L mvfderiv (𝓡 4) (ambientField V) p
  isCovariantDerivativeOnUniv := projected_isCovariantDerivativeOn

theorem projected_data_values :
  (fun (p : S4) (v : TangentSpace (𝓡 4) p) => (ambientTangentEquiv p v : E5)) =
   (fun (p : S4) (v : TangentSpace (𝓡 4) p) => KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation.ambientColumn p (v)) ∧
  (fun (p : S4) (z : E5) => KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation.ambientColumn p (tangentProjection p z)) =
   (fun (p : S4) (z : E5) => z - (inner ℝ (p : E5) z) • (p : E5)) ∧
   projectedConnection.toFun = (fun (V : NativeVectorField) (p : S4) =>
   tangentProjection p ∘L mvfderiv (𝓡 4) (ambientField V) p) := by
  refine ⟨?_, ?_, rfl⟩
  · funext p v
    rfl
  · funext p z
    exact ambient_column_projection p z

theorem projection_values :
  (∀ (p : S4) (z : E5),
   KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation.ambientColumn p (tangentProjection p z) = z - (inner ℝ (p : E5) z) • (p : E5)) ∧
  (∀ (p : S4) (v : TangentSpace (𝓡 4) p), tangentProjection p (KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation.ambientColumn p (v)) = v) := by
  exact ⟨ambient_column_projection, projection_ambient_column⟩

theorem round_gauss_formula :
  ∀ (V : NativeVectorField) (p : S4) (hV : FieldMDiffAt V p)
   (u : TangentSpace (𝓡 4) p),
   mvfderiv (𝓡 4) (ambientField V) p u =
   KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation.ambientColumn p (projectedConnection V p u) - (roundInner p u (V p)) • (p : E5) := by
  intro V p hV u
  have hTangency : (fun q : S4 => inner ℝ (q : E5) (ambientField V q)) = 0 := by
    funext q
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (ambientTangentEquiv q (V q)).property
  have hi : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) p :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)
  have hd := mvfderiv_inner_real ((↑) : S4 → E5) (ambientField V) p u hi
    (ambientField_mdiff V p hV)
  rw [hTangency] at hd
  change mvfderiv (𝓡 4) (fun _ : S4 => (0 : ℝ)) p u = _ at hd
  rw [mvfderiv_const] at hd
  simp only [zero_apply] at hd
  have hn : inner ℝ (p : E5) (mvfderiv (𝓡 4) (ambientField V) p u) =
      -roundInner p u (V p) := by
    simp [roundInner, S4StereographicMetric.roundInner, ambientField,
      S4OutwardNativeOrientation.ambientColumn, mvfderiv] at hd ⊢
    linarith
  change mvfderiv (𝓡 4) (ambientField V) p u =
    KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation.ambientColumn p
      (tangentProjection p (mvfderiv (𝓡 4) (ambientField V) p u)) - _
  rw [ambient_column_projection, hn]
  simp

theorem round_metric_compatibility :
  ∀ (V W : NativeVectorField) (p : S4)
   (hV : FieldMDiffAt V p) (hW : FieldMDiffAt W p) (u : TangentSpace (𝓡 4) p),
   mvfderiv (𝓡 4) (fun (q : S4) => roundInner q (V q) (W q)) p u =
   roundInner p (projectedConnection V p u) (W p) +
   roundInner p (V p) (projectedConnection W p u) := by
  intro V W p hV hW u
  have hv : inner ℝ (p : E5) (ambientField V p) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (ambientTangentEquiv p (V p)).property
  have hw : inner ℝ (p : E5) (ambientField W p) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (ambientTangentEquiv p (W p)).property
  have h := mvfderiv_inner_real (ambientField V) (ambientField W) p u
    (ambientField_mdiff V p hV) (ambientField_mdiff W p hW)
  change mvfderiv (𝓡 4) (fun q : S4 => inner ℝ (ambientField V q) (ambientField W q)) p u = _
  rw [h, round_gauss_formula V p hV u, round_gauss_formula W p hW u]
  simp [roundInner, S4StereographicMetric.roundInner, ambientField,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    hv, hw, real_inner_comm]
  all_goals rfl

private theorem local_chart_field_diff (V : NativeVectorField) (p : S4)
    (hV : FieldMDiffAt V p) :
    DifferentiableAt ℝ
      (VectorField.mpullbackWithin (𝓡 4) (𝓡 4)
        (extChartAt (𝓡 4) p).symm V (Set.range (𝓡 4)))
      (extChartAt (𝓡 4) p p) := by
  have hVwithin : MDifferentiableWithinAt (𝓡 4) (𝓡 4).tangent
      (fun q : S4 => Bundle.TotalSpace.mk' E4 q (V q)) Set.univ p := hV.mdifferentiableWithinAt
  have h := hVwithin.differentiableWithinAt_mpullbackWithin_vectorField
  have hr : Set.range (𝓡 4) = Set.univ := by simp
  rw [Set.preimage_univ, hr, Set.univ_inter, differentiableWithinAt_univ] at h
  rw [hr]
  exact h

private theorem local_chart_bracket (U V : NativeVectorField) (p : S4) :
    VectorField.mlieBracket (𝓡 4) U V p =
      VectorField.lieBracket ℝ
        (VectorField.mpullbackWithin (𝓡 4) (𝓡 4)
          (extChartAt (𝓡 4) p).symm U (Set.range (𝓡 4)))
        (VectorField.mpullbackWithin (𝓡 4) (𝓡 4)
          (extChartAt (𝓡 4) p).symm V (Set.range (𝓡 4)))
        (extChartAt (𝓡 4) p p) := by
  rw [VectorField.mlieBracket, VectorField.mlieBracketWithin_apply, mfderiv_extChartAt_self]
  have hr : Set.range (𝓡 4) = Set.univ := by simp
  rw [hr]
  simp only [ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply,
    Set.preimage_univ, Set.univ_inter, VectorField.lieBracketWithin_univ]
  rfl

private theorem chart_ambient_eventually (V : NativeVectorField) (p : S4) :
    (fun y : E4 => ambientField V ((extChartAt (𝓡 4) p).symm y)) =ᶠ[𝓝 (extChartAt (𝓡 4) p p)]
      (fun y : E4 => fderiv ℝ
        (fun z : E4 => ((extChartAt (𝓡 4) p).symm z : E5)) y
        (VectorField.mpullbackWithin (𝓡 4) (𝓡 4)
          (extChartAt (𝓡 4) p).symm V (Set.range (𝓡 4)) y)) := by
  filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 4) p] with y hy
  have hd : MDifferentiableAt (𝓡 4) (𝓡 4) (extChartAt (𝓡 4) p).symm y := by
    have hd0 := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 4) hy
    have hr : Set.range (𝓡 4) = Set.univ := by simp
    rw [hr, mdifferentiableWithinAt_univ] at hd0
    exact hd0
  have hc := (contMDiff_coe_sphere (E := E5) (n := 4) (m := ∞)).mdifferentiableAt
    (x := (extChartAt (𝓡 4) p).symm y) (by simp)
  have hcomp := mvfderiv_comp_apply (I' := (𝓡 4)) (I := 𝓡 4) y hc hd
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
      (VectorField.mpullbackWithin (𝓡 4) (𝓡 4)
        (extChartAt (𝓡 4) p).symm V (Set.range (𝓡 4)) y))
  have hi := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 4) hy
  have hinv := hi.inverse_apply_eq.mp (rfl :
    (mfderivWithin (𝓡 4) (𝓡 4) (extChartAt (𝓡 4) p).symm
      (Set.range (𝓡 4)) y).inverse (V ((extChartAt (𝓡 4) p).symm y)) = _)
  simp only [VectorField.mpullbackWithin_apply] at hcomp
  have hr : Set.range (𝓡 4) = Set.univ := by simp
  rw [hr, mfderivWithin_univ] at hinv
  rw [hr, mfderivWithin_univ] at hcomp
  change mvfderiv (𝓡 4) (Subtype.val ∘ (extChartAt (𝓡 4) p).symm) y
      ((mfderiv (𝓡 4) (𝓡 4) (extChartAt (𝓡 4) p).symm y).inverse
        (V ((extChartAt (𝓡 4) p).symm y))) =
    mvfderiv (𝓡 4) (Subtype.val : S4 → E5) ((extChartAt (𝓡 4) p).symm y)
      ((mfderiv (𝓡 4) (𝓡 4) (extChartAt (𝓡 4) p).symm y)
        ((mfderiv (𝓡 4) (𝓡 4) (extChartAt (𝓡 4) p).symm y).inverse
          (V ((extChartAt (𝓡 4) p).symm y)))) at hcomp
  rw [← hinv] at hcomp
  rw [mvfderiv_eq_fderiv] at hcomp
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply] at hcomp
  change fderiv ℝ (fun z : E4 => ((extChartAt (𝓡 4) p).symm z : E5)) y
    ((mfderiv (𝓡 4) (𝓡 4) (extChartAt (𝓡 4) p).symm y).inverse
      (V ((extChartAt (𝓡 4) p).symm y))) = _ at hcomp
  rw [VectorField.mpullbackWithin_apply, hr, mfderivWithin_univ]
  change mvfderiv (𝓡 4) (Subtype.val : S4 → E5)
      ((extChartAt (𝓡 4) p).symm y) (V ((extChartAt (𝓡 4) p).symm y)) =
    fderiv ℝ (fun z : E4 => ((extChartAt (𝓡 4) p).symm z : E5)) y
      ((mfderiv (𝓡 4) (𝓡 4) (extChartAt (𝓡 4) p).symm y).inverse
        (V ((extChartAt (𝓡 4) p).symm y)))
  exact hcomp.symm

theorem ambient_bracket_pushforward :
  ∀ (U V : NativeVectorField) (p : S4)
    (hU : FieldMDiffAt U p) (hV : FieldMDiffAt V p),
  mvfderiv (𝓡 4) (ambientField V) p (U p) -
  mvfderiv (𝓡 4) (ambientField U) p (V p) =
  KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation.ambientColumn p
    (VectorField.mlieBracket (𝓡 4) U V p) := by
  intro U V p hU hV
  let φ := (extChartAt (𝓡 4) p).symm
  let x := extChartAt (𝓡 4) p p
  let Uc := VectorField.mpullbackWithin (𝓡 4) (𝓡 4) φ U (Set.range (𝓡 4))
  let Vc := VectorField.mpullbackWithin (𝓡 4) (𝓡 4) φ V (Set.range (𝓡 4))
  let f : E4 → E5 := fun y => (φ y : E5)
  have hφ : ContMDiffAt (𝓡 4) (𝓡 4) ∞ φ x := by
    have hs := contMDiffWithinAt_extChartAt_symm_range_self (I := 𝓡 4) (n := ∞) p
    have hr : Set.range (𝓡 4) = Set.univ := by simp
    rw [hr, contMDiffWithinAt_univ] at hs
    exact hs
  have hf : ContDiffAt ℝ ∞ f x := by
    apply ContMDiffAt.contDiffAt
    exact (contMDiff_coe_sphere (E := E5) (n := 4) (m := ∞)).contMDiffAt.comp x hφ
  have hcU : DifferentiableAt ℝ Uc x := local_chart_field_diff U p hU
  have hcV : DifferentiableAt ℝ Vc x := local_chart_field_diff V p hV
  have hbr := VectorField.fderiv_apply_lieBracket hf (by simp) hcV hcU
  have heV := (chart_ambient_eventually V p).fderiv_eq (𝕜 := ℝ)
  have heU := (chart_ambient_eventually U p).fderiv_eq (𝕜 := ℝ)
  have hDφ : mfderiv (𝓡 4) (𝓡 4) φ x = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 4) x) := by
    simpa [φ, x] using (mfderivWithin_range_extChartAt_symm (I := 𝓡 4) (x := p))
  have hUc : Uc x = U p := by
    dsimp only [Uc, φ, x]
    rw [VectorField.mpullbackWithin_apply, mfderivWithin_range_extChartAt_symm]
    simp only [ContinuousLinearMap.inverse_id]
    change _ = _
    rw [extChartAt_to_inv]
    rfl
  have hVc : Vc x = V p := by
    dsimp only [Vc, φ, x]
    rw [VectorField.mpullbackWithin_apply, mfderivWithin_range_extChartAt_symm]
    simp only [ContinuousLinearMap.inverse_id]
    change _ = _
    rw [extChartAt_to_inv]
    rfl
  have hφx : φ x = p := by simp [φ, x]
  have hVp : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E5) (ambientField V) (φ x) := by
    simpa [hφx] using ambientField_mdiff V p hV
  have hUp : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E5) (ambientField U) (φ x) := by
    simpa [hφx] using ambientField_mdiff U p hU
  have hψV := mvfderiv_comp_apply (I' := (𝓡 4)) (I := 𝓡 4) x hVp
    (hφ.mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (Uc x))
  have hψU := mvfderiv_comp_apply (I' := (𝓡 4)) (I := 𝓡 4) x hUp
    (hφ.mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (Vc x))
  have hψf := mvfderiv_comp_apply (I' := (𝓡 4)) (I := 𝓡 4) x
    ((contMDiff_coe_sphere (E := E5) (n := 4) (m := ∞)).mdifferentiableAt (by simp))
    (hφ.mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (VectorField.lieBracket ℝ Uc Vc x))
  rw [hφx, hDφ] at hψV hψU hψf
  rw [mvfderiv_eq_fderiv] at hψV hψU hψf
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearEquiv.apply_symm_apply] at hψV hψU hψf
  change fderiv ℝ (fun y => ambientField V (φ y)) x (Uc x) =
    mvfderiv (𝓡 4) (ambientField V) p (Uc x) at hψV
  change fderiv ℝ (fun y => ambientField U (φ y)) x (Vc x) =
    mvfderiv (𝓡 4) (ambientField U) p (Vc x) at hψU
  change fderiv ℝ f x (VectorField.lieBracket ℝ Uc Vc x) =
    mvfderiv (𝓡 4) (Subtype.val : S4 → E5) p
      (VectorField.lieBracket ℝ Uc Vc x : E4) at hψf
  have hderV : fderiv ℝ (fun y => ambientField V (φ y)) x (Uc x) =
      mvfderiv (𝓡 4) (ambientField V) p (U p) := by
    simpa [mvfderiv, mfderiv_eq_fderiv, Function.comp_def, hφx, hDφ, hUc, NormedSpace.fromTangentSpace, tangentSpaceCastModel] using hψV
  have hderU : fderiv ℝ (fun y => ambientField U (φ y)) x (Vc x) =
      mvfderiv (𝓡 4) (ambientField U) p (V p) := by
    simpa [mvfderiv, mfderiv_eq_fderiv, Function.comp_def, hφx, hDφ, hVc, NormedSpace.fromTangentSpace, tangentSpaceCastModel] using hψU
  have hderf : fderiv ℝ f x (VectorField.lieBracket ℝ Uc Vc x) =
      S4OutwardNativeOrientation.ambientColumn p (VectorField.lieBracket ℝ Uc Vc x : E4) := by
    simpa [f, mvfderiv, mfderiv_eq_fderiv, S4OutwardNativeOrientation.ambientColumn,
      Function.comp_def, hφx, hDφ, NormedSpace.fromTangentSpace, tangentSpaceCastModel] using hψf
  change fderiv ℝ f x (VectorField.lieBracket ℝ Uc Vc x) =
    fderiv ℝ (fun y => fderiv ℝ f y (Vc y)) x (Uc x) -
      fderiv ℝ (fun y => fderiv ℝ f y (Uc y)) x (Vc x) at hbr
  change fderiv ℝ (fun y => ambientField V (φ y)) x =
    fderiv ℝ (fun y => fderiv ℝ f y (Vc y)) x at heV
  change fderiv ℝ (fun y => ambientField U (φ y)) x =
    fderiv ℝ (fun y => fderiv ℝ f y (Uc y)) x at heU
  rw [← heV, ← heU, hderV, hderU, hderf] at hbr
  rw [local_chart_bracket U V p]
  exact hbr.symm

theorem round_torsion_free :
  ∀ (U V : NativeVectorField) (p : S4)
   (hU : FieldMDiffAt U p) (hV : FieldMDiffAt V p),
   projectedConnection V p (U p) - projectedConnection U p (V p) =
   VectorField.mlieBracket (𝓡 4) U V p := by
  intro U V p hU hV
  have h := congrArg (tangentProjection p) (ambient_bracket_pushforward U V p hU hV)
  simpa [projectedConnection, map_sub, projection_ambient_column] using h

private theorem roundInner_sub_left (p : S4) (x y z : TangentSpace (𝓡 4) p) :
    roundInner p (x - y) z = roundInner p x z - roundInner p y z := by
  simp [roundInner, S4StereographicMetric.roundInner,
    S4OutwardNativeOrientation.ambientColumn, inner_sub_left]

private theorem roundInner_sub_right (p : S4) (x y z : TangentSpace (𝓡 4) p) :
    roundInner p x (y - z) = roundInner p x y - roundInner p x z := by
  simp [roundInner, S4StereographicMetric.roundInner,
    S4OutwardNativeOrientation.ambientColumn, inner_sub_right]

private theorem roundInner_symm (p : S4) (x y : TangentSpace (𝓡 4) p) :
    roundInner p x y = roundInner p y x := by
  exact real_inner_comm _ _

theorem round_koszul_formula :
  ∀ (U V W : NativeVectorField) (p : S4)
   (hU : FieldMDiffAt U p) (hV : FieldMDiffAt V p) (hW : FieldMDiffAt W p),
   roundInner p (projectedConnection V p (U p)) (W p) =
   (mvfderiv (𝓡 4) (fun(q:S4)=>roundInner q (V q) (W q)) p (U p) +
    mvfderiv (𝓡 4) (fun(q:S4)=>roundInner q (W q) (U q)) p (V p) -
    mvfderiv (𝓡 4) (fun(q:S4)=>roundInner q (U q) (V q)) p (W p) -
    roundInner p (V p) (VectorField.mlieBracket (𝓡 4) U W p) -
    roundInner p (W p) (VectorField.mlieBracket (𝓡 4) V U p) +
    roundInner p (U p) (VectorField.mlieBracket (𝓡 4) W V p)) / 2 := by
  intro U V W p hU hV hW
  have h₁ := round_metric_compatibility V W p hV hW (U p)
  have h₂ := round_metric_compatibility W U p hW hU (V p)
  have h₃ := round_metric_compatibility U V p hU hV (W p)
  have t₁ := round_torsion_free U W p hU hW
  have t₂ := round_torsion_free V U p hV hU
  have t₃ := round_torsion_free W V p hW hV
  rw [← t₁, ← t₂, ← t₃]
  simp only [roundInner_sub_left, roundInner_sub_right] at h₁ h₂ h₃ ⊢
  simp only [roundInner_symm] at h₁ h₂ h₃ ⊢
  linarith

-- Unchecked generic Koszul proof candidate; actual original roundInner is retained.
private theorem candidate_C_koszul
    (C : CovariantDerivative (𝓡 4) E4 (TangentSpace (𝓡 4) : S4 → Type)) :
 (∀ (V W : NativeVectorField) (p:S4) (hV:FieldMDiffAt V p) (hW:FieldMDiffAt W p)
   (u:TangentSpace (𝓡 4) p),
   mvfderiv (𝓡 4) (fun(q:S4)=>roundInner q (V q) (W q)) p u =
   roundInner p (C V p u) (W p) + roundInner p (V p) (C W p u)) →
 (∀ (U V : NativeVectorField) (p:S4) (hU:FieldMDiffAt U p) (hV:FieldMDiffAt V p),
   C V p (U p) - C U p (V p) = VectorField.mlieBracket (𝓡 4) U V p) →
 ∀ (U V W : NativeVectorField) (p : S4)
 (hU : FieldMDiffAt U p) (hV : FieldMDiffAt V p) (hW : FieldMDiffAt W p),
 roundInner p (C V p (U p)) (W p) =
 (mvfderiv (𝓡 4) (fun(q:S4)=>roundInner q (V q) (W q)) p (U p) +
  mvfderiv (𝓡 4) (fun(q:S4)=>roundInner q (W q) (U q)) p (V p) -
  mvfderiv (𝓡 4) (fun(q:S4)=>roundInner q (U q) (V q)) p (W p) -
  roundInner p (V p) (VectorField.mlieBracket (𝓡 4) U W p) -
  roundInner p (W p) (VectorField.mlieBracket (𝓡 4) V U p) +
  roundInner p (U p) (VectorField.mlieBracket (𝓡 4) W V p)) / 2 := by
  intro hmetric htorsion U V W p hU hV hW
  have h₁ := hmetric V W p hV hW (U p)
  have h₂ := hmetric W U p hW hU (V p)
  have h₃ := hmetric U V p hU hV (W p)
  have t₁ := htorsion U W p hU hW
  have t₂ := htorsion V U p hV hU
  have t₃ := htorsion W V p hW hV
  rw [← t₁, ← t₂, ← t₃]
  simp only [roundInner_sub_left, roundInner_sub_right] at h₁ h₂ h₃ ⊢
  simp only [roundInner_symm] at h₁ h₂ h₃ ⊢
  linarith

theorem round_connection_unique :
  ∀ (C : CovariantDerivative (𝓡 4) E4 (TangentSpace (𝓡 4) : S4 → Type)),
   (∀ (V W : NativeVectorField) (p:S4) (hV:FieldMDiffAt V p) (hW:FieldMDiffAt W p)
     (u:TangentSpace (𝓡 4) p),
     mvfderiv (𝓡 4) (fun(q:S4)=>roundInner q (V q) (W q)) p u =
     roundInner p (C V p u) (W p) + roundInner p (V p) (C W p u)) →
   (∀ (U V : NativeVectorField) (p:S4) (hU:FieldMDiffAt U p) (hV:FieldMDiffAt V p),
     C V p (U p) - C U p (V p) = VectorField.mlieBracket (𝓡 4) U V p) →
   ∀ (V:NativeVectorField) (p:S4) (hV:FieldMDiffAt V p) (u:TangentSpace (𝓡 4) p),
     C V p u = projectedConnection V p u := by
  intro C hmetric htorsion V p hV u
  let d : TangentSpace (𝓡 4) p := C V p u - projectedConnection V p u
  let U : NativeVectorField := FiberBundle.extend E4 u
  let W : NativeVectorField := FiberBundle.extend E4 d
  have hU : FieldMDiffAt U p := FiberBundle.mdifferentiableAt_extend (𝓡 4) E4 u
  have hW : FieldMDiffAt W p := FiberBundle.mdifferentiableAt_extend (𝓡 4) E4 d
  have hu : U p = u := FiberBundle.extend_apply_self E4 u
  have hw : W p = d := FiberBundle.extend_apply_self E4 d
  have hC := candidate_C_koszul C hmetric htorsion U V W p hU hV hW
  have hP := round_koszul_formula U V W p hU hV hW
  have hpair : roundInner p (C V p u) d = roundInner p (projectedConnection V p u) d := by
    rw [hu, hw] at hC hP
    exact hC.trans hP.symm
  have hself : inner ℝ (S4OutwardNativeOrientation.ambientColumn p d)
      (S4OutwardNativeOrientation.ambientColumn p d) = 0 := by
    dsimp [d] at *
    simp only [roundInner, S4StereographicMetric.roundInner,
      S4OutwardNativeOrientation.ambientColumn, map_sub, inner_sub_left] at hpair ⊢
    linarith
  have hz : S4OutwardNativeOrientation.ambientColumn p d = 0 :=
    (inner_self_eq_zero (𝕜 := ℝ)).mp hself
  have : d = 0 := by
    apply injective_mvfderiv_subtypeVal_sphere (n := 4) p
    simpa [S4OutwardNativeOrientation.ambientColumn, mvfderiv] using hz
  exact sub_eq_zero.mp this

/-- Real-linear ambient gamma map, with exactly the B92 matrix value. -/
private def gammaLinear : E5 →ₗ[ℝ] Mat4 where
  toFun := S4AmbientClifford.G
  map_add' x y := by
    simp [S4AmbientClifford.G, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp [S4AmbientClifford.G, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ext j k
    simp [Complex.real_smul, Complex.ofReal_mul]

private def gammaCLM : E5 →L[ℝ] Mat4 := gammaLinear.toContinuousLinearMap

private theorem gammaCLM_apply (x : E5) : gammaCLM x = S4AmbientClifford.G x := rfl

private def actLinear (m : Mat4) : H4 →ₗ[ℝ] H4 where
  toFun := S4GrassmannConnection.act m
  map_add' x y := by
    ext i
    simp [S4GrassmannConnection.act, Matrix.mulVec_add]
  map_smul' r x := by
    ext i
    simp [S4GrassmannConnection.act, Matrix.mulVec_smul, smul_eq_mul, mul_comm]

private def actCLM (m : Mat4) : H4 →L[ℝ] H4 := (actLinear m).toContinuousLinearMap

private def actionLinear : Mat4 →ₗ[ℝ] (H4 →L[ℝ] H4) where
  toFun := actCLM
  map_add' m n := by
    ext z i
    simp [actCLM, actLinear, S4GrassmannConnection.act, Matrix.add_mulVec]
  map_smul' r m := by
    ext z i
    simp [actCLM, actLinear, S4GrassmannConnection.act, Matrix.smul_mulVec, smul_eq_mul, mul_comm]

private def actionCLM : Mat4 →L[ℝ] (H4 →L[ℝ] H4) := actionLinear.toContinuousLinearMap

private theorem actionCLM_apply (m : Mat4) (z : H4) : actionCLM m z = S4GrassmannConnection.act m z := rfl

/-- Actual matrix-vector differentiation, not a supplied section hypothesis. -/
private theorem act_derivative (F : S4 → Mat4) (ψ : S4 → H4) (p : S4)
    (u : TangentSpace (𝓡 4) p)
    (hF : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Mat4) F p)
    (hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4) ψ p) :
    NormedSpace.fromTangentSpace (S4GrassmannConnection.act (F p) (ψ p))
      ((mfderiv (𝓡 4) 𝓘(ℝ, H4) (fun q => S4GrassmannConnection.act (F q) (ψ q)) p) u) =
      S4GrassmannConnection.act (NormedSpace.fromTangentSpace (F p) ((mfderiv (𝓡 4) 𝓘(ℝ, Mat4) F p) u)) (ψ p) +
        S4GrassmannConnection.act (F p) (NormedSpace.fromTangentSpace (ψ p) ((mfderiv (𝓡 4) 𝓘(ℝ, H4) ψ p) u)) := by
  have hA : MDifferentiableAt (𝓡 4) 𝓘(ℝ, H4 →L[ℝ] H4)
      (fun q => actionCLM (F q)) p :=
    ((actionCLM.contDiff.contMDiff : ContMDiff 𝓘(ℝ, Mat4) 𝓘(ℝ, H4 →L[ℝ] H4) ∞ actionCLM).mdifferentiableAt (by simp)).comp p hF
  have hD := hA.hasMFDerivAt
  have hψD := hψ.hasMFDerivAt
  let dA : TangentSpace (𝓡 4) p →L[ℝ] (H4 →L[ℝ] H4) :=
    (NormedSpace.fromTangentSpace (actionCLM (F p))).toContinuousLinearMap ∘L
      (mfderiv (𝓡 4) 𝓘(ℝ, H4 →L[ℝ] H4) (fun q => actionCLM (F q)) p)
  let dψ : TangentSpace (𝓡 4) p →L[ℝ] H4 :=
    (NormedSpace.fromTangentSpace (ψ p)).toContinuousLinearMap ∘L
      (mfderiv (𝓡 4) 𝓘(ℝ, H4) ψ p)
  have hp : HasMFDerivAt (𝓡 4) 𝓘(ℝ, H4)
      (fun q => actionCLM (F q) (ψ q)) p
      ((NormedSpace.fromTangentSpace (actionCLM (F p) (ψ p))).symm.toContinuousLinearMap ∘L
        ((actionCLM (F p)).comp dψ + (ContinuousLinearMap.apply ℝ H4 (ψ p)).comp dA)) := by
    exact ⟨hD.1.clm_apply hψD.1, by simpa [dA, dψ] using! hD.2.clm_apply hψD.2⟩
  have hc := mvfderiv_comp_apply (I' := 𝓡 4) (I := 𝓘(ℝ, Mat4)) p
    ((actionCLM.contDiff.contMDiff : ContMDiff 𝓘(ℝ, Mat4) 𝓘(ℝ, H4 →L[ℝ] H4) ∞ actionCLM).mdifferentiableAt (by simp)) hF u
  have hc' : dA u = actionCLM (NormedSpace.fromTangentSpace (F p)
      ((mfderiv (𝓡 4) 𝓘(ℝ, Mat4) F p) u)) := by
    simpa [dA, mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, Function.comp_def] using hc
  have hval := congrArg (fun d => NormedSpace.fromTangentSpace (actionCLM (F p) (ψ p)) (d u)) hp.mfderiv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.coe_coe, map_add, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.apply_apply] at hval
  simpa [actionCLM_apply, dψ, hc', add_comm] using hval

private def leftMulLinear (m : Mat4) : Mat4 →ₗ[ℝ] Mat4 where
  toFun := fun n => m * n
  map_add' x y := mul_add m x y
  map_smul' r x := by
    ext i j
    simp [Matrix.mul_apply, Finset.mul_sum, smul_eq_mul, mul_assoc, mul_left_comm]

private def leftMulCLM (m : Mat4) : Mat4 →L[ℝ] Mat4 :=
  (leftMulLinear m).toContinuousLinearMap

private def matrixMulLinear : Mat4 →ₗ[ℝ] (Mat4 →L[ℝ] Mat4) where
  toFun := leftMulCLM
  map_add' m n := by
    ext x i j
    simp [leftMulCLM, leftMulLinear, add_mul]
  map_smul' r m := by
    ext x i j
    simp [leftMulCLM, leftMulLinear, Matrix.mul_apply, Finset.mul_sum, smul_eq_mul, mul_assoc]

private def matrixMulCLM : Mat4 →L[ℝ] (Mat4 →L[ℝ] Mat4) :=
  matrixMulLinear.toContinuousLinearMap

private theorem matrixMulCLM_apply (m n : Mat4) : matrixMulCLM m n = m * n := rfl

-- Unchecked derivative of the actual ambient gamma map.
private theorem gamma_field_mdiff (V : NativeVectorField) (p : S4)
    (hV : FieldMDiffAt V p) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, Mat4)
      (fun q => S4AmbientClifford.G (ambientField V q)) p := by
  have hG : MDifferentiableAt 𝓘(ℝ, E5) 𝓘(ℝ, Mat4) gammaCLM (ambientField V p) :=
    (gammaCLM.contDiff.contMDiff : ContMDiff 𝓘(ℝ, E5) 𝓘(ℝ, Mat4) ∞ gammaCLM).mdifferentiableAt (by simp)
  exact hG.comp p (ambientField_mdiff V p hV)

private theorem gamma_field_derivative (V : NativeVectorField) (p : S4)
    (hV : FieldMDiffAt V p) (u : TangentSpace (𝓡 4) p) :
    mvfderiv (𝓡 4) (fun q => S4AmbientClifford.G (ambientField V q)) p u =
      S4AmbientClifford.G (mvfderiv (𝓡 4) (ambientField V) p u) := by
  have hG : MDifferentiableAt 𝓘(ℝ, E5) 𝓘(ℝ, Mat4) gammaCLM (ambientField V p) :=
    (gammaCLM.contDiff.contMDiff : ContMDiff 𝓘(ℝ, E5) 𝓘(ℝ, Mat4) ∞ gammaCLM).mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply (I' := 𝓡 4) (I := 𝓘(ℝ, E5)) p hG
    (ambientField_mdiff V p hV) u
  simpa [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv,
    gammaCLM_apply, Function.comp_def] using h

-- Unchecked real-base derivative of the actual elementwise-norm matrix product.
private theorem matrix_derivative (F G : S4 → Mat4) (p : S4)
    (u : TangentSpace (𝓡 4) p)
    (hF : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Mat4) F p)
    (hG : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Mat4) G p) :
    mvfderiv (𝓡 4) (fun q => F q * G q) p u =
      (mvfderiv (𝓡 4) F p u) * G p + F p * (mvfderiv (𝓡 4) G p u) := by
  have hA : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Mat4 →L[ℝ] Mat4)
      (fun q => matrixMulCLM (F q)) p :=
    ((matrixMulCLM.contDiff.contMDiff : ContMDiff 𝓘(ℝ, Mat4) 𝓘(ℝ, Mat4 →L[ℝ] Mat4) ∞ matrixMulCLM).mdifferentiableAt (by simp)).comp p hF
  have hD := hA.hasMFDerivAt
  have hGD := hG.hasMFDerivAt
  let dA : TangentSpace (𝓡 4) p →L[ℝ] (Mat4 →L[ℝ] Mat4) :=
    (NormedSpace.fromTangentSpace (matrixMulCLM (F p))).toContinuousLinearMap ∘L
      (mfderiv (𝓡 4) 𝓘(ℝ, Mat4 →L[ℝ] Mat4) (fun q => matrixMulCLM (F q)) p)
  let dG : TangentSpace (𝓡 4) p →L[ℝ] Mat4 :=
    (NormedSpace.fromTangentSpace (G p)).toContinuousLinearMap ∘L
      (mfderiv (𝓡 4) 𝓘(ℝ, Mat4) G p)
  have hp : HasMFDerivAt (𝓡 4) 𝓘(ℝ, Mat4)
      (fun q => matrixMulCLM (F q) (G q)) p
      ((NormedSpace.fromTangentSpace (matrixMulCLM (F p) (G p))).symm.toContinuousLinearMap ∘L
        ((matrixMulCLM (F p)).comp dG + (ContinuousLinearMap.apply ℝ Mat4 (G p)).comp dA)) := by
    exact ⟨hD.1.clm_apply hGD.1, by simpa [dA, dG] using! hD.2.clm_apply hGD.2⟩
  have hc := mvfderiv_comp_apply (I' := 𝓡 4) (I := 𝓘(ℝ, Mat4)) p
    ((matrixMulCLM.contDiff.contMDiff : ContMDiff 𝓘(ℝ, Mat4) 𝓘(ℝ, Mat4 →L[ℝ] Mat4) ∞ matrixMulCLM).mdifferentiableAt (by simp)) hF u
  have hc' : dA u = matrixMulCLM (NormedSpace.fromTangentSpace (F p)
      ((mfderiv (𝓡 4) 𝓘(ℝ, Mat4) F p) u)) := by
    simpa [dA, mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, Function.comp_def] using hc
  have hval := congrArg (fun d => NormedSpace.fromTangentSpace (matrixMulCLM (F p) (G p)) (d u)) hp.mfderiv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.coe_coe, map_add, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.apply_apply] at hval
  simpa [matrixMulCLM_apply, dG, hc', mvfderiv, add_comm] using hval

-- Unchecked finite matrix cancellation; hypotheses are later supplied by actual Clifford values.
private theorem clifford_commutator_algebra (g a b : Mat4) (r : ℂ)
    (hg : g * g = 1) (hga : g * a + a * g = 0)
    (hgb : g * b + b * g = 0)
    (hab : a * b + b * a = ((2 : ℂ) * r) • (1 : Mat4)) :
    ((1 / 2 : ℂ) • (g * a)) * (g * b) -
      (g * b) * ((1 / 2 : ℂ) • (g * a)) =
      -(a * b) + r • (1 : Mat4) := by
  have hag : a * g = -(g * a) := add_eq_zero_iff_eq_neg.mp (by simpa [add_comm] using hga)
  have hbg : b * g = -(g * b) := add_eq_zero_iff_eq_neg.mp (by simpa [add_comm] using hgb)
  have h₁ : (g * a) * (g * b) = -(a * b) := by
    rw [mul_assoc, ← mul_assoc a g b, hag, neg_mul, mul_neg,
      ← mul_assoc g (g * a) b, ← mul_assoc g g a, hg, one_mul]
  have h₂ : (g * b) * (g * a) = -(b * a) := by
    rw [mul_assoc, ← mul_assoc b g a, hbg, neg_mul, mul_neg,
      ← mul_assoc g (g * b) a, ← mul_assoc g g b, hg, one_mul]
  simp only [smul_mul_assoc, mul_smul_comm, h₁, h₂]
  have hba : b * a = ((2 : ℂ) * r) • (1 : Mat4) - a * b := by
    apply eq_sub_iff_add_eq.mpr
    simpa [add_comm] using hab
  rw [hba]
  first | module

private theorem ambient_anticomm_local (x y : E5) :
    S4AmbientClifford.G x * S4AmbientClifford.G y +
      S4AmbientClifford.G y * S4AmbientClifford.G x =
      ((2 : ℂ) * (inner ℝ x y : ℂ)) • (1 : Mat4) := by
  have h := S4AmbientClifford.ambient_clifford.1 x y
  simpa [PiLp.inner_apply, Real.inner_apply, map_sum, mul_comm] using h

private theorem actual_clifford_commutator (p : S4)
    (u v : TangentSpace (𝓡 4) p) :
    S4GrassmannConnection.connectionForm p u * S4NativeClifford.nativeClifford p v -
      S4NativeClifford.nativeClifford p v * S4GrassmannConnection.connectionForm p u =
      -(S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p u) *
        S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p v)) +
      (roundInner p u v : ℂ) • (1 : Mat4) := by
  let g := S4AmbientClifford.G (p : E5)
  let a := S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p u)
  let b := S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p v)
  have hg : g * g = 1 := (S4AmbientClifford.ambient_clifford.2.2 p).1
  have hu : inner ℝ (p : E5) (S4OutwardNativeOrientation.ambientColumn p u) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (ambientTangentEquiv p u).property
  have hv : inner ℝ (p : E5) (S4OutwardNativeOrientation.ambientColumn p v) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (ambientTangentEquiv p v).property
  have hga : g * a + a * g = 0 := by
    simpa [g, a, hu] using ambient_anticomm_local (p : E5) (S4OutwardNativeOrientation.ambientColumn p u)
  have hgb : g * b + b * g = 0 := by
    simpa [g, b, hv] using ambient_anticomm_local (p : E5) (S4OutwardNativeOrientation.ambientColumn p v)
  have hab : a * b + b * a = ((2 : ℂ) * (roundInner p u v : ℂ)) • (1 : Mat4) := by
    simpa [a, b, roundInner, S4StereographicMetric.roundInner,
      S4OutwardNativeOrientation.ambientColumn] using
      ambient_anticomm_local (S4OutwardNativeOrientation.ambientColumn p u)
        (S4OutwardNativeOrientation.ambientColumn p v)
  exact clifford_commutator_algebra g a b (roundInner p u v : ℂ) hg hga hgb hab

theorem clifford_matrix_compatibility :
  ∀ (V : NativeVectorField) (p : S4) (hV : FieldMDiffAt V p)
   (u : TangentSpace (𝓡 4) p),
   mvfderiv (𝓡 4) (fun (q:S4) => KnotHolonomy.ProofExecution20261113.S4NativeClifford.nativeClifford q (V q)) p u +
     (KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.connectionForm p u * KnotHolonomy.ProofExecution20261113.S4NativeClifford.nativeClifford p (V p) -
      KnotHolonomy.ProofExecution20261113.S4NativeClifford.nativeClifford p (V p) * KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.connectionForm p u) =
   KnotHolonomy.ProofExecution20261113.S4NativeClifford.nativeClifford p (projectedConnection V p u) := by
  intro V p hV u
  let G₀ : S4 → Mat4 := fun q => S4AmbientClifford.G (q : E5)
  let Gᵥ : S4 → Mat4 := fun q => S4AmbientClifford.G (ambientField V q)
  have hG₀ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Mat4) G₀ p := by
    have hi := (contMDiff_coe_sphere (E := E5) (n := 4) (m := ∞)).mdifferentiableAt (x := p) (by simp)
    exact ((gammaCLM.contDiff.contMDiff : ContMDiff 𝓘(ℝ, E5) 𝓘(ℝ, Mat4) ∞ gammaCLM).mdifferentiableAt (by simp)).comp p hi
  have hGᵥ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Mat4) Gᵥ p := gamma_field_mdiff V p hV
  have hd := matrix_derivative G₀ Gᵥ p u hG₀ hGᵥ
  have hg₀ : mvfderiv (𝓡 4) G₀ p u =
      S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p u) := by
    simpa [G₀, mvfderiv] using S4GrassmannConnection.gamma_sphere_derivative p u
  have hgv : mvfderiv (𝓡 4) Gᵥ p u =
      S4AmbientClifford.G (mvfderiv (𝓡 4) (ambientField V) p u) :=
    gamma_field_derivative V p hV u
  have hgamma : S4AmbientClifford.G (mvfderiv (𝓡 4) (ambientField V) p u) =
      S4AmbientClifford.G (S4OutwardNativeOrientation.ambientColumn p (projectedConnection V p u)) -
        (roundInner p u (V p)) • S4AmbientClifford.G (p : E5) := by
    rw [round_gauss_formula V p hV u]
    change gammaLinear (_ - _ • _) = _
    simp only [map_sub, map_smul, gammaLinear]
    rfl
  have hc := actual_clifford_commutator p u (V p)
  have hsq : S4AmbientClifford.G (p : E5) * S4AmbientClifford.G (p : E5) = 1 :=
    (S4AmbientClifford.ambient_clifford.2.2 p).1
  have hscalar : (roundInner p u (V p)) • S4AmbientClifford.G (p : E5) =
      (roundInner p u (V p) : ℂ) • S4AmbientClifford.G (p : E5) := by
    ext i j
    simp [Complex.real_smul]
  change mvfderiv (𝓡 4) (fun q => G₀ q * Gᵥ q) p u + _ = _
  rw [hd, hg₀, hgv, hgamma, hscalar, hc]
  simp only [G₀, Gᵥ, ambientField, S4NativeClifford.nativeClifford,
    mul_sub, mul_smul_comm, hsq, smul_mul_assoc, mul_one]
  abel

private theorem nativeClifford_field_mdiff (V : NativeVectorField) (p : S4)
    (hV : FieldMDiffAt V p) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, Mat4)
      (fun q => S4NativeClifford.nativeClifford q (V q)) p := by
  have hG : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Mat4)
      (fun q : S4 => S4AmbientClifford.G (q : E5)) p := by
    have hi := (contMDiff_coe_sphere (E := E5) (n := 4) (m := ∞)).mdifferentiableAt
      (x := p) (by simp)
    exact ((gammaCLM.contDiff.contMDiff : ContMDiff 𝓘(ℝ, E5) 𝓘(ℝ, Mat4) ∞ gammaCLM).mdifferentiableAt (by simp)).comp p hi
  have hF := gamma_field_mdiff V p hV
  have hM : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Mat4 →L[ℝ] Mat4)
      (fun q : S4 => matrixMulCLM (S4AmbientClifford.G (q : E5))) p :=
    ((matrixMulCLM.contDiff.contMDiff : ContMDiff 𝓘(ℝ, Mat4) 𝓘(ℝ, Mat4 →L[ℝ] Mat4) ∞ matrixMulCLM).mdifferentiableAt (by simp)).comp p hG
  have h := hM.clm_apply hF
  simpa [matrixMulCLM_apply, S4NativeClifford.nativeClifford, ambientField] using h

private theorem act_add_matrix (a b : Mat4) (z : H4) :
    S4GrassmannConnection.act (a + b) z =
      S4GrassmannConnection.act a z + S4GrassmannConnection.act b z := by
  ext i
  simp [S4GrassmannConnection.act, Matrix.add_mulVec]

private theorem act_sub_matrix (a b : Mat4) (z : H4) :
    S4GrassmannConnection.act (a - b) z =
      S4GrassmannConnection.act a z - S4GrassmannConnection.act b z := by
  ext i
  simp [S4GrassmannConnection.act, Matrix.sub_mulVec]

private theorem act_mul_matrix (a b : Mat4) (z : H4) :
    S4GrassmannConnection.act (a * b) z =
      S4GrassmannConnection.act a (S4GrassmannConnection.act b z) := by
  ext i
  simp [S4GrassmannConnection.act, Matrix.mulVec_mulVec]

private theorem act_add_vector (a : Mat4) (x y : H4) :
    S4GrassmannConnection.act a (x + y) =
      S4GrassmannConnection.act a x + S4GrassmannConnection.act a y := by
  ext i
  simp [S4GrassmannConnection.act, Matrix.mulVec_add]


theorem clifford_product_compatibility :
  ∀ (V : NativeVectorField) (ψ : S4 → H4) (p : S4)
   (hV : FieldMDiffAt V p) (hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ,H4) ψ p)
   (u : TangentSpace (𝓡 4) p),
   KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.covariant p u
     (fun(q:S4)=>KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.act (KnotHolonomy.ProofExecution20261113.S4NativeClifford.nativeClifford q (V q)) (ψ q)) =
   KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.act (KnotHolonomy.ProofExecution20261113.S4NativeClifford.nativeClifford p (projectedConnection V p u)) (ψ p) +
   KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.act (KnotHolonomy.ProofExecution20261113.S4NativeClifford.nativeClifford p (V p))
     (KnotHolonomy.ProofExecution20261113.S4GrassmannConnection.covariant p u ψ) := by
  intro V ψ p hV hψ u
  let F : S4 → Mat4 := fun q => S4NativeClifford.nativeClifford q (V q)
  have hF : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Mat4) F p := nativeClifford_field_mdiff V p hV
  have hd := act_derivative F ψ p u hF hψ
  have hm := clifford_matrix_compatibility V p hV u
  change mvfderiv (𝓡 4) (fun q => S4GrassmannConnection.act (F q) (ψ q)) p u +
      S4GrassmannConnection.act (S4GrassmannConnection.connectionForm p u)
        (S4GrassmannConnection.act (F p) (ψ p)) = _
  rw [show mvfderiv (𝓡 4) (fun q => S4GrassmannConnection.act (F q) (ψ q)) p u =
      S4GrassmannConnection.act (mvfderiv (𝓡 4) F p u) (ψ p) +
      S4GrassmannConnection.act (F p) (mvfderiv (𝓡 4) ψ p u) by simpa [mvfderiv] using hd]
  change _ = S4GrassmannConnection.act (S4NativeClifford.nativeClifford p (projectedConnection V p u)) (ψ p) +
    S4GrassmannConnection.act (F p) (mvfderiv (𝓡 4) ψ p u +
      S4GrassmannConnection.act (S4GrassmannConnection.connectionForm p u) (ψ p))
  change mvfderiv (𝓡 4) F p u +
    (S4GrassmannConnection.connectionForm p u * F p - F p * S4GrassmannConnection.connectionForm p u) = _ at hm
  rw [← hm]
  simp only [act_add_matrix, act_sub_matrix, act_mul_matrix, act_add_vector]
  abel


end KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection

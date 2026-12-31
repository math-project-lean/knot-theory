import KnotHolonomy.FullContracts20261013.CobordismPerturbations
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndMatricesActOnTheirActualAdjointFibers

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPerturbationHasItsActualSignedEndLift

universe u

open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.FullContracts20261013.ASDSectors

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

private abbrev EndDomain := UnitS3 × Completion.PositiveTime

private def TangentPackage
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) : Prop :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  (∃ D : ∀ (side : Bool) (p : EndDomain)
      (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)),
      TangentSpace Completion.ambientEndModel p ≃L[ℝ]
        TangentSpace (𝓡 4) (ASDGeometry.endPoint S.completion side p hp),
    ∀ side p hp v, D side p hp v = ASDGeometry.endVector S.completion side p hp v) ∧
  ∀ (side side' : Bool) (p p' : EndDomain),
    ASDGeometry.openEndMap (d := d) side p = ASDGeometry.openEndMap (d := d) side' p' →
      side = side' ∧ p = p'

private def MatrixPackage
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) : Prop :=
  ∀ (side : Bool) (p : EndDomain)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)),
    let q := ASDGeometry.endPoint S.completion side p hp
    ∃ L : su2 →L[ℝ] ASDAdjoint.Fiber S.bundle q,
      ∀ (M : su2) (z : S.bundle.Fiber q),
        ASDReference.endCoefficient S.bundle side q
          (ASDAdjoint.AdjointFiber.toEnd _ (L M) z) =
        WithLp.toLp 2 (fun i => ∑ j : Fin 2, (M : Matrix2) i j *
          ASDReference.endCoefficient S.bundle side q z j)

private theorem pair_eta {X : Type*} (x : Fin 2 → X) : ![x 0, x 1] = x := by
  funext i
  fin_cases i <;> rfl

private def wedgeWithScalar {X Y : Type*}
    [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]
    (a : X →L[ℝ] ℝ) (b : X →L[ℝ] Y) : X [⋀^Fin 2]→L[ℝ] Y := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := Ne.symm h10
  let f (x : Fin 2 → X) : Y := a (x 0) • b (x 1) - a (x 1) • b (x 0)
  let m : X [×2]→L[ℝ] Y :=
    { toFun := f
      map_update_add' := by
        intro _ x i v w
        have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi with rfl | rfl
        · simp only [f, Function.update_apply, ite_eq_right h10, ite_true]
          rw [a.map_add, b.map_add, add_smul, smul_add]
          abel
        · simp only [f, Function.update_apply, ite_eq_right h01, ite_true]
          rw [a.map_add, b.map_add, add_smul, smul_add]
          abel
      map_update_smul' := by
        intro _ x i r v
        have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi with rfl | rfl
        · simp only [f, Function.update_apply, ite_eq_right h10, ite_true]
          simp only [map_smul, smul_eq_mul, smul_sub, smul_smul, mul_comm]
        · simp only [f, Function.update_apply, ite_eq_right h01, ite_true]
          simp only [map_smul, smul_eq_mul, smul_sub, smul_smul, mul_comm]
      cont :=
        ((a.continuous.comp (continuous_apply 0)).smul (b.continuous.comp (continuous_apply 1))).sub
        ((a.continuous.comp (continuous_apply 1)).smul (b.continuous.comp (continuous_apply 0))) }
  refine ⟨m, ?_⟩
  intro x i j h hij
  have hx : x 0 = x 1 := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h
    · exact h.symm
    · exact (hij rfl).elim
  change a (x 0) • b (x 1) - a (x 1) • b (x 0) = 0
  rw [hx, sub_self]

private theorem wedgeWithScalar_apply {X Y : Type*}
    [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]
    (a : X →L[ℝ] ℝ) (b : X →L[ℝ] Y) (v w : X) :
    wedgeWithScalar a b ![v,w] = a v • b w - a w • b v := rfl

private theorem extend_over_range {I M : Type*} {F : M → Type*}
    [∀ q, Zero (F q)] (e : I → M) (he : Function.Injective e) (f : ∀ i, F (e i)) :
    ∃ W : ∀ q, F q, (∀ i, W (e i) = f i) ∧ (∀ q, q ∉ range e → W q = 0) := by
  classical
  let W (q : M) : F q := if hq : q ∈ range e then hq.choose_spec ▸ f hq.choose else 0
  have hValue (i j : I) (h : e j = e i) : (h ▸ f j : F (e i)) = f i := by
    have hj : j = i := he h
    subst j
    rfl
  refine ⟨W, ?_, ?_⟩
  · intro i
    change (if hq : e i ∈ range e then hq.choose_spec ▸ f hq.choose else (0 : F (e i))) = f i
    rw [dite_eq_left (mem_range_self i)]
    exact hValue i _ _
  · intro q hq
    exact dite_eq_right hq

private theorem endCoefficient_injective
    {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G)
    (side : Bool) (p : EndDomain)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    Function.Injective (ASDReference.endCoefficient E side (ASDGeometry.endPoint G side p hp)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let q := ASDGeometry.endPoint G side p hp
  let pe : UnitS3 × Completion.EndTime := (p.1, Completion.positiveTimeToEndTime p.2)
  let e := if side then E.outer else E.inner
  letI : e.IsLinear ℂ := by cases side <;> dsimp [e] <;> infer_instance
  have hb : q.val ∈ e.baseSet := by
    cases side
    · exact E.inner_end ⟨pe, rfl⟩
    · exact E.outer_end ⟨pe, rfl⟩
  let c := e.continuousLinearEquivAt ℂ q.val hb
  have h (z : E.Fiber q) : ASDReference.endCoefficient E side q z = c z := by
    rw [Trivialization.continuousLinearEquivAt_apply]
    cases side <;> rfl
  intro a b hab
  exact c.injective ((h a).symm.trans (hab.trans (h b)))

private def endSpatialCLM {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (side : Bool) (p : EndDomain)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    TangentSpace Completion.ambientEndModel p →L[ℝ]
      TangentSpace (𝓡 3) (ASDGeometry.endBoundaryPoint G side p hp) :=
  ((mfderiv (𝓡 3) (𝓡 3)
    (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) → UnitS3)
    (ASDGeometry.endBoundaryPoint G side p hp)).inverse).comp
      (ContinuousLinearMap.fst ℝ (Model 3) ℝ)

private def signedVelocityCLM (side : Bool) (p : EndDomain) :
    TangentSpace Completion.ambientEndModel p →L[ℝ] ℝ :=
  ASDGeometry.endTimeSign side • ContinuousLinearMap.snd ℝ (Model 3) ℝ

private def liftedGradient
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (P : CobordismPerturbations.Data K)
    (V : ∀ side, CobordismPerturbations.SmoothGradientOutput nu (P.family side))
    (A : S.bundle.NativeConnection) (R : CobordismPerturbations.EndRestrictionOutput S A)
    (side : Bool) (p : EndDomain) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    TangentSpace Completion.ambientEndModel p →L[ℝ] su2 := by
  let q := ASDGeometry.endBoundaryPoint S.completion side p hp
  let B := R.connection side p.2 ht
  let F := (V side).gradient (P.fixed side) B
  let T := (V side).gradient (P.transition side) B
  let L : TangentSpace Completion.ambientEndModel p →L[ℝ] Matrix2 :=
    (2 * Real.pi ^ 2 : ℝ) • (P.cutoff side p.2.val • ((F.val q).comp (endSpatialCLM S.completion side p hp))) +
    (2 * Real.pi ^ 2 : ℝ) • (P.bump side p.2.val • ((T.val q).comp (endSpatialCLM S.completion side p hp)))
  have hL (v : TangentSpace Completion.ambientEndModel p) : L v ∈ su2 := by
    change (2 * Real.pi ^ 2 : ℝ) •
        (P.cutoff side p.2.val • F.val q (endSpatialCLM S.completion side p hp v)) +
      (2 * Real.pi ^ 2 : ℝ) •
        (P.bump side p.2.val • T.val q (endSpatialCLM S.completion side p hp v)) ∈ su2
    exact su2.add_mem (su2.smul_mem _ (su2.smul_mem _ (F.property.1 q _)))
      (su2.smul_mem _ (su2.smul_mem _ (T.property.1 q _)))
  exact (L.toLinearMap.codRestrict su2.toSubmodule hL).toContinuousLinearMap

private theorem liftedGradient_value
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (P : CobordismPerturbations.Data K)
    (V : ∀ side, CobordismPerturbations.SmoothGradientOutput nu (P.family side))
    (A : S.bundle.NativeConnection) (R : CobordismPerturbations.EndRestrictionOutput S A)
    (side : Bool) (p : EndDomain) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (v : TangentSpace Completion.ambientEndModel p) :
    (liftedGradient S P V A R side p ht hp v : Matrix2) =
      P.normalizedGradient nu V side p.2.val (R.connection side p.2 ht)
        (ASDGeometry.endBoundaryPoint S.completion side p hp)
        (ASDGeometry.endSpatialVector S.completion side p hp v) := rfl

/-- The actual end parameters determine a dependent 2-form at each active point. -/
private theorem signed_lift_from_coordinates
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (P : CobordismPerturbations.Data K)
    (V : ∀ side, CobordismPerturbations.SmoothGradientOutput nu (P.family side))
    (A : S.bundle.NativeConnection) (R : CobordismPerturbations.EndRestrictionOutput S A)
    (hT : TangentPackage S) (hM : MatrixPackage S) :
    ∃! W : ASDClosedGraph.TwoForm S.bundle, CobordismPerturbations.LiftRepresents S P V A R W := by
  classical
  let G := S.completion
  let E := S.bundle
  let Q := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  obtain ⟨⟨D, hD⟩, hCoords⟩ := hT
  choose L hL using hM
  let Valid (side : Bool) (p : EndDomain) :=
    ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)
  let I := Σ side : Bool, {p : EndDomain // 1 < p.2.val ∧ Valid side p}
  let index (side : Bool) (p : EndDomain) (ht : 1 < p.2.val) (hp : Valid side p) : I :=
    ⟨side, ⟨p, ht, hp⟩⟩
  let point (i : I) : Q := ASDGeometry.endPoint G i.1 i.2.val i.2.property.2
  let Form (q : Q) := TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q
  let Kform (i : I) : Form (point i) :=
    let side := i.1
    let p := i.2.val
    let ht := i.2.property.1
    let hp := i.2.property.2
    let inv := (D side p hp).symm.toContinuousLinearMap
    let time := (signedVelocityCLM side p).comp inv
    let grad := ((L side p hp).comp (liftedGradient S P V A R side p ht hp)).comp inv
    wedgeWithScalar (X := TangentSpace (𝓡 4) (point i)) (Y := ASDAdjoint.Fiber E (point i)) time grad
  have hPoint : Function.Injective point := by
    rintro ⟨s,p⟩ ⟨t,p'⟩ h
    have hv := hCoords s t p.val p'.val (congrArg Subtype.val h)
    obtain ⟨hs, hp⟩ := hv
    subst t
    have hh : p = p' := Subtype.ext hp
    subst p'
    rfl
  obtain ⟨W, hOn, hOff⟩ := extend_over_range (F := Form) point hPoint Kform
  have hActive (q : Q) : CobordismPerturbations.ActiveEnd S q ↔ q ∈ range point := by
    constructor
    · rintro ⟨side,p,ht,hp,rfl⟩
      exact mem_range_self (index side p ht hp)
    · rintro ⟨i,rfl⟩
      exact ⟨i.1, i.2.val, i.2.property.1, i.2.property.2, rfl⟩
  have hEnd (side : Bool) (p : EndDomain) (ht : 1 < p.2.val) (hp : Valid side p)
      (v w : TangentSpace Completion.ambientEndModel p) :
      W (ASDGeometry.endPoint G side p hp)
          ![ASDGeometry.endVector G side p hp v, ASDGeometry.endVector G side p hp w] =
        L side p hp
          (ASDGeometry.signedEndVelocity side v • liftedGradient S P V A R side p ht hp w -
           ASDGeometry.signedEndVelocity side w • liftedGradient S P V A R side p ht hp v) := by
    let i := index side p ht hp
    change W (point i) ![ASDGeometry.endVector G side p hp v, ASDGeometry.endVector G side p hp w] = _
    rw [hOn i, ← hD side p hp v, ← hD side p hp w]
    let inv := (D side p hp).symm.toContinuousLinearMap
    change wedgeWithScalar ((signedVelocityCLM side p).comp inv)
      (((L side p hp).comp (liftedGradient S P V A R side p ht hp)).comp inv)
      ![D side p hp v,D side p hp w] = _
    rw [wedgeWithScalar_apply]
    have hInv (x : TangentSpace Completion.ambientEndModel p) : inv (D side p hp x) = x :=
      (D side p hp).symm_apply_apply x
    simp only [ContinuousLinearMap.comp_apply, hInv, map_sub, map_smul]
    rfl
  have hRep : CobordismPerturbations.LiftRepresents S P V A R W := by
    refine ⟨fun q hq => hOff q (fun h => hq ((hActive q).mpr h)), ?_⟩
    intro side p ht hp v w z
    rw [hEnd side p ht hp v w]
    rw [hL side p hp]
    change WithLp.toLp 2 (fun i => ∑ j : Fin 2,
      (ASDGeometry.signedEndVelocity side v •
        (liftedGradient S P V A R side p ht hp w : Matrix2) -
       ASDGeometry.signedEndVelocity side w •
        (liftedGradient S P V A R side p ht hp v : Matrix2)) i j *
        ASDReference.endCoefficient E side (ASDGeometry.endPoint G side p hp) z j) = _
    rw [liftedGradient_value, liftedGradient_value]
  refine ⟨W, hRep, ?_⟩
  intro W' hW'
  funext q
  by_cases hq : CobordismPerturbations.ActiveEnd S q
  · obtain ⟨side,p,ht,hp,rfl⟩ := hq
    apply ContinuousAlternatingMap.ext
    intro x
    let v := (D side p hp).symm (x 0)
    let w := (D side p hp).symm (x 1)
    have hPair : ![ASDGeometry.endVector G side p hp v, ASDGeometry.endVector G side p hp w] = x := by
      rw [← hD side p hp v, ← hD side p hp w,
        show D side p hp v = x 0 from (D side p hp).apply_symm_apply (x 0),
        show D side p hp w = x 1 from (D side p hp).apply_symm_apply (x 1)]
      exact pair_eta x
    rw [← hPair]
    apply Subtype.ext
    change ASDAdjoint.AdjointFiber.toEnd _ (W' _ _) = ASDAdjoint.AdjointFiber.toEnd _ (W _ _)
    apply ContinuousLinearMap.ext
    intro z
    apply endCoefficient_injective E side p hp
    exact (hW'.2 side p ht hp v w z).trans (hRep.2 side p ht hp v w z).symm
  · exact (hW'.1 q hq).trans (hRep.1 q hq).symm

/-- The fixed original end restriction has exactly one pointwise signed perturbation lift. -/
theorem the_original_perturbation_has_its_actual_signed_end_lift :
  ∀ {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega)
    (P : CobordismPerturbations.Data K)
    (V : ∀ side, CobordismPerturbations.SmoothGradientOutput nu (P.family side))
    (A : S.bundle.NativeConnection) (R : CobordismPerturbations.EndRestrictionOutput S A),
    ∃! W : ASDClosedGraph.TwoForm S.bundle, CobordismPerturbations.LiftRepresents S P V A R W := by
  intro K d nu omega S P V A R
  exact signed_lift_from_coordinates S P V A R
    (OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents.the_original_perturbed_open_ends_have_their_actual_inverse_tangents S)
    (OriginalASDPerturbedEndMatricesActOnTheirActualAdjointFibers.the_original_perturbed_end_matrices_act_on_their_actual_adjoint_fibers S)

#print axioms the_original_perturbation_has_its_actual_signed_end_lift

end KnotHolonomy.ProofExecution20261113.OriginalASDPerturbationHasItsActualSignedEndLift

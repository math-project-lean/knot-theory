import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeConjugation

/-!
The conjugation correction is packaged as a genuine alternating two-form in
the original adjoint fiber.  It represents the actual exterior derivative of
the actual physical variation, on the same background and with the same a.e.
measure.  The statement does not postulate any completed operator realization.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

section Algebra
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]

private theorem singleton_update (X : V) :
    Function.update (0 : Fin 1 → V) 0 X = ![X] := by
  ext i
  fin_cases i
  simp

/-- The original degree-one continuous multilinear tensor, read as a
continuous linear map with precisely the same values. -/
def actualOneTensorLinear
    (b : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) W) : V →L[ℝ] W where
  toFun X := b ![X]
  map_add' X Y := by
    simpa only [singleton_update] using b.map_update_add (0 : Fin 1 → V) 0 X Y
  map_smul' c X := by
    simpa only [singleton_update, RingHom.id_apply] using
      b.map_update_smul (0 : Fin 1 → V) 0 c X
  cont := by
    apply b.cont.comp
    exact continuous_pi fun i => by fin_cases i; exact continuous_id

theorem actualOneTensorLinear_apply
    (b : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) W) (X : V) :
    actualOneTensorLinear b X = b ![X] := rfl

def actualScalarVectorWedgeValue (a : V →L[ℝ] ℝ) (b : V →L[ℝ] W)
    (v : Fin 2 → V) : W := a (v 0) • b (v 1) - a (v 1) • b (v 0)

private theorem actualScalarVectorWedgeValue_add
    (a : V →L[ℝ] ℝ) (b : V →L[ℝ] W)
    (v : Fin 2 → V) (i : Fin 2) (X Y : V) :
    actualScalarVectorWedgeValue a b (Function.update v i (X + Y)) =
      actualScalarVectorWedgeValue a b (Function.update v i X) +
        actualScalarVectorWedgeValue a b (Function.update v i Y) := by
  fin_cases i <;> simp [actualScalarVectorWedgeValue, map_add, add_smul, smul_add] <;> module

private theorem actualScalarVectorWedgeValue_smul
    (a : V →L[ℝ] ℝ) (b : V →L[ℝ] W)
    (v : Fin 2 → V) (i : Fin 2) (c : ℝ) (X : V) :
    actualScalarVectorWedgeValue a b (Function.update v i (c • X)) =
      c • actualScalarVectorWedgeValue a b (Function.update v i X) := by
  fin_cases i <;> simp [actualScalarVectorWedgeValue, map_smul, smul_smul,
    smul_sub, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]

/-- Scalar covector wedge a vector-valued one-form, with its genuine
alternation and continuity proofs. -/
def actualScalarVectorWedge (a : V →L[ℝ] ℝ) (b : V →L[ℝ] W) :
    V [⋀^Fin 2]→L[ℝ] W where
  toContinuousMultilinearMap :=
    { toMultilinearMap := MultilinearMap.mk' (actualScalarVectorWedgeValue a b)
        (actualScalarVectorWedgeValue_add a b) (actualScalarVectorWedgeValue_smul a b)
      cont := ((a.cont.comp (continuous_apply 0)).smul
        (b.cont.comp (continuous_apply 1))).sub
          ((a.cont.comp (continuous_apply 1)).smul (b.cont.comp (continuous_apply 0))) }
  map_eq_zero_of_eq' v i j hv hij := by
    change actualScalarVectorWedgeValue a b v = 0
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change v 0 = v 1 at hv
      simp only [actualScalarVectorWedgeValue, hv, sub_self]
    · change v 1 = v 0 at hv
      simp only [actualScalarVectorWedgeValue, hv, sub_self]
    · exact (hij rfl).elim

theorem actualScalarVectorWedge_apply (a : V →L[ℝ] ℝ) (b : V →L[ℝ] W)
    (v : Fin 2 → V) :
    actualScalarVectorWedge a b v = a (v 0) • b (v 1) - a (v 1) • b (v 0) := rfl

end Algebra

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G)

def nativeLogWedge (phi : ASDGeometry.Complement G → ℝ)
    (b : ASDAdjoint.CovariantTensor E 1) : ASDClosedGraph.TwoForm E :=
  fun q => actualScalarVectorWedge (mvfderiv (𝓡 4) (fun r => Real.log (phi r)) q)
    (actualOneTensorLinear (b q))

theorem nativeLogWedge_apply (phi : ASDGeometry.Complement G → ℝ)
    (b : ASDAdjoint.CovariantTensor E 1) (q : ASDGeometry.Complement G)
    (X Y : TangentSpace (𝓡 4) q) :
    nativeLogWedge E phi b q ![X,Y] =
      mvfderiv (𝓡 4) (fun r => Real.log (phi r)) q X • b q ![Y] -
        mvfderiv (𝓡 4) (fun r => Real.log (phi r)) q Y • b q ![X] := rfl

theorem nativeAdjointToEnd_add_apply (q : ASDGeometry.Complement G)
    (a b : ASDAdjoint.Fiber E q) (s : E.Fiber q) :
    ASDAdjoint.AdjointFiber.toEnd _ (a + b) s =
      ASDAdjoint.AdjointFiber.toEnd _ a s + ASDAdjoint.AdjointFiber.toEnd _ b s := rfl

theorem nativeAdjointToEnd_sub_apply (q : ASDGeometry.Complement G)
    (a b : ASDAdjoint.Fiber E q) (s : E.Fiber q) :
    ASDAdjoint.AdjointFiber.toEnd _ (a - b) s =
      ASDAdjoint.AdjointFiber.toEnd _ a s - ASDAdjoint.AdjointFiber.toEnd _ b s := rfl

theorem nativeAdjointToEnd_smul_apply (q : ASDGeometry.Complement G)
    (c : ℝ) (a : ASDAdjoint.Fiber E q) (s : E.Fiber q) :
    ASDAdjoint.AdjointFiber.toEnd _ (c • a) s =
      c • ASDAdjoint.AdjointFiber.toEnd _ a s := by
  have h := congrArg (fun L : E.Fiber q →L[ℝ] E.Fiber q => L s)
    ((ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)).map_smul c a)
  convert h using 1 <;> rfl

variable {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)
  (J : ASDAdjoint.Geometry E) (g : ASDGeometry.Metric G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- Both antisymmetrized native derivative terms use the same X, Y and the
same variation b; the correction is the actual tensor d(log phi) wedge b. -/
theorem nativeExteriorAction_conjugated
    (a b : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (q : ASDGeometry.Complement G) (X Y : TangentSpace (𝓡 4) q) (s : E.Fiber q) :
    (phi q)⁻¹ •
      (ASDLinearization.covariantAction E J g Aref Dref a (fun r => phi r • b r) q X Y s -
        ASDLinearization.covariantAction E J g Aref Dref a (fun r => phi r • b r) q Y X s) =
      (ASDLinearization.covariantAction E J g Aref Dref a b q X Y s -
        ASDLinearization.covariantAction E J g Aref Dref a b q Y X s) +
      ASDAdjoint.AdjointFiber.toEnd _ (nativeLogWedge E phi b q ![X,Y]) s := by
  rw [smul_sub, nativeCovariantAction_conjugated E atlas J g Aref Dref a b hb h,
    nativeCovariantAction_conjugated E atlas J g Aref Dref a b hb h,
    nativeLogWedge_apply, nativeAdjointToEnd_sub_apply,
    nativeAdjointToEnd_smul_apply, nativeAdjointToEnd_smul_apply]
  module

def nativeWeightedExteriorForm (phi : ASDGeometry.Complement G → ℝ)
    (b : ASDAdjoint.CovariantTensor E 1) (F : ASDClosedGraph.TwoForm E) :
    ASDClosedGraph.TwoForm E := fun q => phi q • (F q + nativeLogWedge E phi b q)

/-- Original weak representation is transported to the actual physical
variation by the proved native product rule.  The one F supplied here is used
on both sides, with its explicitly constructed correction. -/
theorem nativeExteriorDerivativeRepresents_weighted
    (mu : ASDGeometry.VolumeMeasure G)
    (a b : ASDAdjoint.CovariantTensor E 1)
    (hb : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel b)
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (F : ASDClosedGraph.TwoForm E)
    (hF : ASDLinearization.ExteriorDerivativeRepresents E J g mu Aref Dref a b F) :
    ASDLinearization.ExteriorDerivativeRepresents E J g mu Aref Dref a
      (fun q => phi q • b q) (nativeWeightedExteriorForm E phi b F) := by
  filter_upwards [hF] with q hq
  intro X Y s
  have hc := nativeExteriorAction_conjugated E atlas J g Aref Dref a b hb h q X Y s
  rw [← hq X Y s, ← nativeAdjointToEnd_add_apply] at hc
  change ASDAdjoint.AdjointFiber.toEnd _
    (phi q • (F q ![X,Y] + nativeLogWedge E phi b q ![X,Y])) s = _
  rw [nativeAdjointToEnd_smul_apply, ← hc, smul_smul,
    mul_inv_cancel₀ ((h.1.2.1 q).1.ne'), one_smul]

/-- The actual wedge correction has precisely the constant tail rate on the
original end directions, including the irreducible rate zero. -/
theorem nativeLogWedge_endVectors
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (b : ASDAdjoint.CovariantTensor E 1)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (v w : TangentSpace Completion.ambientEndModel p) :
    let q := ASDGeometry.endPoint G side p hp
    nativeLogWedge E phi b q
      ![ASDGeometry.endVector G side p hp v, ASDGeometry.endVector G side p hp w] =
      (actualEndLogRate reducible delta side * v.2) •
        b q ![ASDGeometry.endVector G side p hp w] -
      (actualEndLogRate reducible delta side * w.2) •
        b q ![ASDGeometry.endVector G side p hp v] := by
  dsimp only
  rw [nativeLogWedge_apply, regularEndRescaling_log_endVector G E atlas h side p ht hp v,
    regularEndRescaling_log_endVector G E atlas h side p ht hp w]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

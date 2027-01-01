import KnotHolonomy.ContractRevision20261020.NativeProductEndHilbertConnection
import KnotHolonomy.ContractRevision20261020.NativeProductEndElectricForm

/-! The spatial derivative of the SAME original adjoint section is the
actual native Hilbert adjoint connection of the retained boundary B.
Both the point and tangent vector are the original product-end maps.
No independently supplied product connection or derivative is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261020.NativeProductEndHilbertSpatial
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Analysis.SU2AngularConnection
open NativeEndAdjointConnection NativeProductEndAdjointConnection
open NativeProductEndAdjointFrame NativeProductEndHilbertConnection
open NativeProductEndElectricForm NativeEndTranslation NativeEndParameterGeometry
open NativeAdjointModelIdentification NativeWeakCurvatureConstruction NativeSharpCommutatorBound

attribute [local instance] LieRing.ofAssociativeRing
local instance : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule

/-- Literal action of the model endomorphism in its unchanged standard
complex basis. This is needed to retain every matrix term of B. -/
theorem nativeAdjointModel_action_entries (A : AdjointModel) (v : SU2Model) (i : Fin 2) :
    AdjointFiber.toEnd SU2Model A v i = ∑ j : Fin 2, modelMatrix A i j * v j := by
  have hv : v = ∑ j : Fin 2, v j • EuclideanSpace.basisFun (Fin 2) ℂ j := by
    simpa only [EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr v).symm
  calc
    AdjointFiber.toEnd SU2Model A v i =
        AdjointFiber.toEnd SU2Model A
          (∑ j : Fin 2, v j • EuclideanSpace.basisFun (Fin 2) ℂ j) i :=
      congrArg (fun w : SU2Model => AdjointFiber.toEnd SU2Model A w i) hv
    _ = ∑ j : Fin 2, modelMatrix A i j * v j := by
      simp only [Fin.sum_univ_two,map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,
        smul_eq_mul,modelMatrix]
      ring

theorem nativeActualToNative_action (B : su2) (v : SU2Model) :
    AdjointFiber.toEnd SU2Model (actualToNative B) v =
      WithLp.toLp 2 (fun i => ∑ j : Fin 2, (B : Matrix2) i j * v j) := by
  have hB : modelMatrix (actualToNative B) = (B : Matrix2) :=
    congrArg (fun C : su2 => (C : Matrix2)) (nativeToActual_actualToNative B)
  ext i
  change AdjointFiber.toEnd SU2Model (actualToNative B) v i =
    ∑ j : Fin 2, (B : Matrix2) i j * v j
  rw [nativeAdjointModel_action_entries,hB]

/-- Reading the full matrix commutator gives precisely the native
Hilbert adjoint action, with its diagonal stabilizer retained. -/
theorem nativeEndHilbertReadout_matrix_commutator (B : su2) (A : AdjointModel) :
    nativeEndHilbertReadout
      ((WithLp.toLp 2 (fun i => ∑ j : Fin 2, (B : Matrix2) i j *
          AdjointFiber.toEnd SU2Model A (EuclideanSpace.basisFun (Fin 2) ℂ 0) j) -
        AdjointFiber.toEnd SU2Model A (WithLp.toLp 2 (fun i => ∑ j : Fin 2,
          (B : Matrix2) i j * (EuclideanSpace.basisFun (Fin 2) ℂ 0) j))),
       (WithLp.toLp 2 (fun i => ∑ j : Fin 2, (B : Matrix2) i j *
          AdjointFiber.toEnd SU2Model A (EuclideanSpace.basisFun (Fin 2) ℂ 1) j) -
        AdjointFiber.toEnd SU2Model A (WithLp.toLp 2 (fun i => ∑ j : Fin 2,
          (B : Matrix2) i j * (EuclideanSpace.basisFun (Fin 2) ℂ 1) j)))) =
      SU2HilbertTrace.adjoint B (nativeHilbertEquiv A) := by
  have hcomm (v : SU2Model) :
      AdjointFiber.toEnd SU2Model (actualCommutator SU2Model (actualToNative B) A) v =
        WithLp.toLp 2 (fun i => ∑ j : Fin 2, (B : Matrix2) i j *
          AdjointFiber.toEnd SU2Model A v j) -
          AdjointFiber.toEnd SU2Model A
            (WithLp.toLp 2 (fun i => ∑ j : Fin 2, (B : Matrix2) i j * v j)) := by
    rw [actualCommutator_apply,nativeActualToNative_action,nativeActualToNative_action]
  rw [← hcomm,← hcomm,nativeEndHilbertReadout_model,nativeHilbert_commutator]
  have hB : SU2HilbertTrace.toActual (nativeHilbertEquiv (actualToNative B)) = B := by
    change SU2HilbertTrace.toActual (SU2HilbertTrace.toActual.symm
      (nativeToActual (actualToNative B))) = B
    rw [SU2HilbertTrace.toActual.apply_symm_apply,nativeToActual_actualToNative]
  rw [hB]

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (B : ASDReference.BoundaryConnections (K := K))
  (hA : ASDReference.EndReferenceCondition E B Aref)

include hA in
/-- The original induced derivative in every product tangent direction.
The connection coefficient is the exact original B evaluated on the
exact original endSpatialVector; all perturbation terms remain separate. -/
theorem nativeProductEndHilbertConnection_product (side : Bool)
    (T : Section E) (hT : SmoothSection E J T)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (ht : 1 < p.2.val) (X : TangentSpace Completion.ambientEndModel p) :
    letI := G.ambientCharts; letI := G.ambientManifold
    let q := ASDGeometry.endPoint G side p hp
    nativeProductEndHilbertFrame E side p hp (Dref.val T q (ASDGeometry.endVector G side p hp X)) =
      mvfderiv Completion.ambientEndModel (nativeProductEndHilbertSection E side T) p X +
        SU2HilbertTrace.adjoint
          ⟨(B side).val (ASDGeometry.endBoundaryPoint G side p hp)
              (ASDGeometry.endSpatialVector G side p hp X),
            (B side).property.1 _ _⟩
          (nativeProductEndHilbertFrame E side p hp (T q)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  dsimp only
  let q := ASDGeometry.endPoint G side p hp
  let v0 := EuclideanSpace.basisFun (Fin 2) ℂ 0
  let v1 := EuclideanSpace.basisFun (Fin 2) ℂ 1
  let Bx : su2 := ⟨(B side).val (ASDGeometry.endBoundaryPoint G side p hp)
    (ASDGeometry.endSpatialVector G side p hp X),(B side).property.1 _ _⟩
  let c := nativeEndAdjointValue E side q (T q)
  let d0 := mvfderiv Completion.ambientEndModel (nativeProductEndAdjointColumn E side T v0) p X
  let d1 := mvfderiv Completion.ambientEndModel (nativeProductEndAdjointColumn E side T v1) p X
  let k := fun v : SU2Model =>
    WithLp.toLp 2 (fun i => ∑ j : Fin 2, (Bx : Matrix2) i j * c v j) -
      c (WithLp.toLp 2 (fun i => ∑ j : Fin 2, (Bx : Matrix2) i j * v j))
  have h0 := nativeProductEndAdjointConnection_column E J Aref Dref B hA side T hT p hp ht X v0
  have h1 := nativeProductEndAdjointConnection_column E J Aref Dref B hA side T hT p hp ht X v1
  have hpairs :
      (nativeEndAdjointValue E side q (Dref.val T q (ASDGeometry.endVector G side p hp X)) v0,
       nativeEndAdjointValue E side q (Dref.val T q (ASDGeometry.endVector G side p hp X)) v1) =
        (d0,d1) + (k v0,k v1) := by
    apply Prod.ext
    · change nativeEndAdjointValue E side q
        (Dref.val T q (ASDGeometry.endVector G side p hp X)) v0 = d0 + k v0
      dsimp only at h0
      rw [h0]
      change d0 + _ - _ = d0 + (_ - _)
      abel
    · change nativeEndAdjointValue E side q
        (Dref.val T q (ASDGeometry.endVector G side p hp X)) v1 = d1 + k v1
      dsimp only at h1
      rw [h1]
      change d1 + _ - _ = d1 + (_ - _)
      abel
  have hk : nativeEndHilbertReadout (k v0,k v1) =
      SU2HilbertTrace.adjoint Bx (nativeProductEndHilbertFrame E side p hp (T q)) := by
    have hc : c = fun v => AdjointFiber.toEnd SU2Model
        (nativeProductEndAdjointFrame E side p hp (T q)) v := by
      funext v
      exact nativeEndAdjointValue_eq_productFrame E side p hp (T q) v
    dsimp only [k]
    rw [hc]
    exact nativeEndHilbertReadout_matrix_commutator Bx (nativeProductEndAdjointFrame E side p hp (T q))
  have h := congrArg nativeEndHilbertReadout hpairs
  rw [map_add,nativeEndHilbertReadout_value E side p hp,hk] at h
  rw [nativeProductEndHilbertSection_mvfderiv E J side T hT p hp]
  exact h

/-- The literal time slice of the SAME end-frame section. -/
def nativeProductEndHilbertSlice (side : Bool) (T : Section E) (t : Completion.PositiveTime)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)) :
    SU2HilbertTrace.HilbertSU2 :=
  nativeProductEndHilbertSection E side T (x.val,t)

theorem nativeProductEndHilbertSlice_contMDiff (side : Bool)
    (T : Section E) (hT : SmoothSection E J T) (t : Completion.PositiveTime) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff (𝓡 3) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
      (nativeProductEndHilbertSlice E side T t) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro x
  have hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
  have hsrc : ContMDiffAt (𝓡 3) Completion.ambientEndModel ∞
      (fun y : KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) side) => (y.val,t)) x :=
    contMDiff_subtype_val.contMDiffAt.prodMk contMDiffAt_const
  exact (nativeProductEndHilbertSection_contMDiffAt E J side T hT (x.val,t) hp).comp x hsrc

/-- An actual smooth section in the original native 3D carrier. -/
def nativeProductEndHilbertSmoothSlice (side : Bool)
    (T : Section E) (hT : SmoothSection E J T) (t : Completion.PositiveTime) :
    ConeSmoothSection (ASDGeometry.endKnot (K := K) side) SU2HilbertTrace.HilbertSU2 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact ⟨nativeProductEndHilbertSlice E side T t,
    (contMDiff_trivial_section_iff (𝓡 3) SU2HilbertTrace.HilbertSU2 _).mpr
      (nativeProductEndHilbertSlice_contMDiff E J side T hT t)⟩

theorem nativeProductEndHilbertSlice_mvfderiv (side : Bool)
    (T : Section E) (hT : SmoothSection E J T) (t : Completion.PositiveTime)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (X : TangentSpace (𝓡 3) x) :
    letI := G.ambientCharts; letI := G.ambientManifold
    mvfderiv (𝓡 3) (nativeProductEndHilbertSlice E side T t) x X =
      mvfderiv Completion.ambientEndModel (nativeProductEndHilbertSection E side T) (x.val,t)
        ((mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
            (ASDGeometry.endKnot (K := K) side) → UnitS3) x) X,0) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
  have hiv : ContMDiff (𝓡 3) (𝓡 3) ∞
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) side) → UnitS3) := contMDiff_subtype_val
  have hi : MDifferentiableAt (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) side) → UnitS3) x :=
    (hiv x).mdifferentiableAt (by simp)
  have hf := (nativeProductEndHilbertSection_contMDiffAt E J side T hT (x.val,t) hp).mdifferentiableAt (by simp)
  have h := congrArg (fun L => L X)
    (mvfderiv_comp x hf (hi.prodMk mdifferentiableAt_const))
  rw [mfderiv_prodMk hi mdifferentiableAt_const,mfderiv_const] at h
  exact h

include hA in
/-- On each actual end slice, the original induced reference derivative
is exactly the original native Hilbert connection of B, on the SAME
smooth section.  This fixes the spatial connection used by the Hessian. -/
theorem nativeProductEndHilbertConnection_spatial (side : Bool)
    (T : Section E) (hT : SmoothSection E J T) (t : Completion.PositiveTime)
    (ht : 1 < t.val)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (X : TangentSpace (𝓡 3) x) :
    letI := G.ambientCharts; letI := G.ambientManifold
    let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
    let q := ASDGeometry.endPoint G side (x.val,t) hp
    nativeProductEndHilbertFrame E side (x.val,t) hp
      (Dref.val T q (nativeProductEndSpatialLift (G := G) side (x.val,t) hp X)) =
      hilbertNativeAdjointConnection (𝓡 3) (B side).val (B side).property.1
        (nativeProductEndHilbertSlice E side T t) x X := by
  letI := G.ambientCharts; letI := G.ambientManifold
  dsimp only
  let hp := (nativeOpenEnd_offAxis_iff G side (x.val,t)).mpr x.property
  let Y : TangentSpace Completion.ambientEndModel (x.val,t) :=
    ((mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) side) → UnitS3) x) X,0)
  have hx : ASDGeometry.endBoundaryPoint G side (x.val,t) hp = x := by
    apply Subtype.ext
    rfl
  have hX : ASDGeometry.endSpatialVector G side (x.val,t) hp Y = X :=
    (boundaryInclusion_isInvertible (ASDGeometry.endKnot (K := K) side) x).inverse_apply_self X
  have h := nativeProductEndHilbertConnection_product E J Aref Dref B hA
    side T hT (x.val,t) hp ht Y
  dsimp only at h
  rw [hX] at h
  rw [nativeProductEndSpatialLift_apply]
  rw [hilbertNativeAdjointConnection_apply,nativeProductEndHilbertSlice_mvfderiv E J side T hT t x X]
  rw [nativeProductEndHilbertSlice,nativeProductEndHilbertSection_apply E side T (x.val,t) hp]
  exact h

#print axioms nativeProductEndHilbertConnection_product
#print axioms nativeProductEndHilbertSlice_contMDiff
#print axioms nativeProductEndHilbertConnection_spatial

end KnotHolonomy.ContractRevision20261020.NativeProductEndHilbertSpatial

import KnotHolonomy.ContractRevision20261031.FixedScalarResidueColumn
import KnotHolonomy.ContractRevision20261031.ActualNormalMeridianEndBound
import KnotHolonomy.ContractRevision20261031.ActualNormalEndResidueContinuity
import KnotHolonomy.ContractRevision20261031.ActualAbelianBoundaryScalarConnection

/-!
The same end frame, original Abelian boundary matrix, and actual rank-one
residue determine the first residue eigenvalue up to sign. The original
normal-reference/end comparison and actual smooth axis limit internally
supply every approximation. Weight zero is handled by the finite algebra,
not excluded by a new input. The original physical projection is retained.

This first-column eigenvalue is sufficient for the subsequent scalar
period/eigencharacter calculation. It does not identify the actual loop
with a prescribed positive meridian or complete that period calculation.
SOURCE_ONLY until native and recursive-axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261031.ActualNormalEndResidueEigenvalue
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDGeometry ASDNormalConventions
open EndpointIndexContracts
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261029.ActualNormalResidueAlgebra
open NativeNormalMeridianCoordinates ActualNormalMeridianRegularBound
open ActualBoundaryNormalEndPotential ActualNormalMeridianEndBound ActualNormalEndResidueContinuity
open ActualAbelianBoundaryScalarConnection FixedScalarResidueColumn

universe u
variable {K : Representative} {d : ImmersedDisk K}
  (G : Geometry d) (E : FramedSU2Bundle.{u} d G) (R : NormalReduction E)

/-- Same literal residue, conjugated only by the original retained frame. -/
def originalEndResidueOperator (side : Bool) (q : R.neighborhood) : SU2Model →L[ℂ] SU2Model :=
  ((originalAmbientEndFrame G E side).continuousLinearMapAt ℂ q.val).comp
    ((residueEnd E R q).comp ((originalAmbientEndFrame G E side).symmL ℂ q.val))

theorem originalEndResidueOperator_readback (side : Bool) (q : R.neighborhood)
    (hq : q.val ∈ (originalAmbientEndFrame G E side).baseSet) (v : SU2Model) :
    originalEndResidueOperator G E R side q v =
      originalAmbientEndResidueColumn G E R side q v := by
  dsimp only [originalEndResidueOperator,ContinuousLinearMap.comp_apply]
  rw [residueEnd_apply]
  unfold originalAmbientEndResidueColumn
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℂ
    (originalAmbientEndFrame G E side) hq,
    Trivialization.continuousLinearMapAt_apply_of_mem ℝ
      (originalAmbientEndFrame G E side) hq]

theorem originalEndResidueOperator_square (side : Bool) (q : R.neighborhood)
    (hq : q.val ∈ (originalAmbientEndFrame G E side).baseSet) (v : SU2Model) :
    originalEndResidueOperator G E R side q
      (originalEndResidueOperator G E R side q v) = -v := by
  let e := originalAmbientEndFrame G E side
  change e.continuousLinearMapAt ℂ q.val
    (residueEnd E R q (e.symmL ℂ q.val
      (e.continuousLinearMapAt ℂ q.val (residueEnd E R q (e.symmL ℂ q.val v))))) = -v
  rw [e.symmL_continuousLinearMapAt hq]
  simp only [residueEnd_apply]
  rw [residueAction_square,map_neg,e.continuousLinearMapAt_symmL hq]

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

private theorem originalEndSurfaceAtTwo_frame_mem (side : Bool) (s : Circle) :
    Completion.surfaceMap d (originalEndSurfaceAtTwo (d := d) side s) ∈
      (originalAmbientEndFrame S.completion S.bundle side).baseSet := by
  letI := S.completion.ambientCharts
  cases side with
  | false =>
    change Completion.surfaceMap d (Completion.innerSurfaceEnd d (s,⟨2,by norm_num⟩)) ∈
      S.bundle.inner.baseSet
    rw [Completion.surfaceMap_innerEnd]
    exact S.bundle.inner_end ⟨(unknotRepresentative s,⟨2,by norm_num⟩),rfl⟩
  | true =>
    change Completion.surfaceMap d (Completion.outerSurfaceEnd d (s,⟨2,by norm_num⟩)) ∈
      S.bundle.outer.baseSet
    rw [Completion.surfaceMap_outerEnd]
    exact S.bundle.outer_end ⟨(K s,⟨2,by norm_num⟩),rfl⟩

include hS in
theorem originalEndNormalCircle_frame_radius (side : Bool) (s : Circle) :
    let p := originalEndSurfaceAtTwo (d := d) side s
    let C := S.metricData.normalCharts p
    let x := baseCoordinates (C.chart.symm (Completion.surfaceMap d p))
    ∃ radius : ℝ, 0 < radius ∧ ∀ r : ℝ, 0 < r → r < radius → ∀ t : ℝ,
      C.chart (nativeMeridianCoordinates x r t) ∈
        (originalAmbientEndFrame S.completion S.bundle side).baseSet := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let p := originalEndSurfaceAtTwo (d := d) side s
  let C := S.metricData.normalCharts p
  let z := C.chart.symm (Completion.surfaceMap d p)
  let x := baseCoordinates z
  have hp : Completion.surfaceMap d p ∈ C.chart.target := hS.metric.2.1.1 p
  have hz : z ∈ C.chart.source := C.chart.map_target hp
  have hn : z 2=0 ∧ z 3=0 := (C.surface_iff z hz).mp (by
    rw [show C.chart z=Completion.surfaceMap d p from C.chart.right_inv hp]
    exact ⟨p,rfl⟩)
  have haxis : axisCoordinates x=z := by
    ext i
    fin_cases i <;> simp [x,baseCoordinates,axisCoordinates,EuclideanSpace.basisFun_apply,
      hn.1,hn.2]
  have hx : axisCoordinates x ∈ C.chart.source := haxis.symm ▸ hz
  have heq : C.chart (axisCoordinates x)=Completion.surfaceMap d p := by
    rw [haxis]
    exact C.chart.right_inv hp
  let e := originalAmbientEndFrame S.completion S.bundle side
  have he : C.chart (axisCoordinates x) ∈ e.baseSet := by
    rw [heq]
    exact originalEndSurfaceAtTwo_frame_mem S side s
  have hnear : C.chart ⁻¹' e.baseSet ∈ 𝓝 (axisCoordinates x) :=
    (C.chart.continuousAt hx).preimage_mem_nhds (e.open_baseSet.mem_nhds he)
  obtain ⟨radius,hradius,hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨radius,hradius,?_⟩
  intro r hr hrr t
  apply hball
  rw [Metric.mem_ball,dist_eq_norm,(nativeMeridianCoordinates_geometry x hr t).2.2.2.2.1]
  exact hrr

theorem boundary_firstColumn (hAb : AbelianBoundary S) (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side))
    (X : TangentSpace (𝓡 3) p) :
    WithLp.toLp 2 (fun i => ∑ j : Fin 2, ((S.boundary side).val p X) i j * firstUnit j) =
      diagonalColumn (matrixDiagonalImag ((S.boundary side).val p X)) := by
  obtain ⟨a,ha⟩ := (hAb side).2 p X
  change (S.boundary side).val p X = a • H at ha
  rw [ha]
  have ha' : matrixDiagonalImag (a • H) = a := by
    simp [matrixDiagonalImag_apply,H,Complex.real_smul]
  rw [ha']
  ext i
  fin_cases i <;> simp [diagonalColumn,firstUnit,EuclideanSpace.basisFun_apply,
    Fin.sum_univ_two,H,Complex.real_smul]

include hS in
/-- Every approximation needed by the finite sign argument is internally
supplied from the same original normal/end laws and same axis column. -/
theorem actualNormalEndResidue_firstColumn_approx
    (hAb : AbelianBoundary S) (side : Bool) (s : Circle) :
    let p := originalEndSurfaceAtTwo (d := d) side s
    let q : S.normalReduction.neighborhood :=
      ⟨Completion.surfaceMap d p,S.normalReduction.contains_surface ⟨p,rfl⟩⟩
    ∀ epsilon : ℝ, 0 < epsilon → ∃ (a : ℝ) (v : SU2Model),
      ‖v-originalAmbientEndResidueColumn S.completion S.bundle S.normalReduction side q firstUnit‖
        < epsilon ∧ ‖diagonalColumn a+omega • v‖ < epsilon := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let p := originalEndSurfaceAtTwo (d := d) side s
  let C := S.metricData.normalCharts p
  let x := baseCoordinates (C.chart.symm (Completion.surfaceMap d p))
  let q : S.normalReduction.neighborhood :=
    ⟨Completion.surfaceMap d p,S.normalReduction.contains_surface ⟨p,rfl⟩⟩
  change ∀ epsilon : ℝ, 0 < epsilon → ∃ (a : ℝ) (v : SU2Model),
    ‖v-originalAmbientEndResidueColumn S.completion S.bundle S.normalReduction side q firstUnit‖
      < epsilon ∧ ‖diagonalColumn a+omega • v‖ < epsilon
  intro epsilon hepsilon
  obtain ⟨Rb,B0,hRb,hB0,herror⟩ :=
    exists_actualBoundaryNormalMeridian_residue_error S hS side s firstUnit
  obtain ⟨Rc,hRc,hclose⟩ :=
    actualBoundaryNormalResidue_uniform_axis_limit S hS side s firstUnit epsilon hepsilon
  obtain ⟨Rf,hRf,hframe⟩ := originalEndNormalCircle_frame_radius S hS side s
  let r := min Rb (min Rc (min Rf (epsilon/(B0+1))))/2
  have hm : 0 < min Rb (min Rc (min Rf (epsilon/(B0+1)))) :=
    lt_min hRb (lt_min hRc (lt_min hRf (div_pos hepsilon (by positivity))))
  have hr : 0 < r := div_pos hm (by norm_num)
  have hrmin : r < min Rb (min Rc (min Rf (epsilon/(B0+1)))) := by
    dsimp [r]
    linarith
  have hrb : r < Rb := hrmin.trans_le (min_le_left _ _)
  have hrc : r < Rc := (hrmin.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hrf : r < Rf := ((hrmin.trans_le (min_le_right _ _)).trans_le
    (min_le_right _ _)).trans_le (min_le_left _ _)
  have hre : r < epsilon/(B0+1) := ((hrmin.trans_le (min_le_right _ _)).trans_le
    (min_le_right _ _)).trans_le (min_le_right _ _)
  have hbr : B0*r < epsilon := by
    have h := (lt_div_iff₀ (by positivity : 0 < B0+1)).mp hre
    nlinarith
  obtain ⟨gamma,anchor,hgamma,hval,herror⟩ := herror r hr hrb
  obtain ⟨hN,herror0⟩ := herror 0
  let q0 : S.normalReduction.neighborhood := ⟨(gamma 0).val,hN⟩
  let v := originalAmbientEndResidueColumn S.completion S.bundle S.normalReduction side q0 firstUnit
  let A := (S.boundary side).val (endBoundary S.completion side anchor (gamma 0))
    (mfderiv (𝓡 4) (𝓡 3) (endBoundary S.completion side anchor) (gamma 0)
      (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma 0 1))
  refine ⟨matrixDiagonalImag A,v,?_,?_⟩
  · have he : (gamma 0).val ∈
        (originalAmbientEndFrame S.completion S.bundle side).baseSet := by
      rw [hval 0]
      exact hframe r hr hrf 0
    have hc := hclose r hr hrc 0
    rw [← hval 0,originalAmbientEndResidueTotalColumn_apply S.completion S.bundle
      S.normalReduction side q0 he firstUnit] at hc
    exact hc
  · have hact := boundary_firstColumn S hAb side
      (endBoundary S.completion side anchor (gamma 0))
      (mfderiv (𝓡 4) (𝓡 3) (endBoundary S.completion side anchor) (gamma 0)
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma 0 1))
    rw [hact] at herror0
    exact herror0.trans_lt hbr

include hS in
/-- Same physical rank-one residue, retained in its actual end frame.
The omega=0 branch is internal and neither sign is prescribed. -/
theorem actualNormalEndResidue_firstColumn_sign
    (hAb : AbelianBoundary S) (side : Bool) (s : Circle) :
    let p := originalEndSurfaceAtTwo (d := d) side s
    let q : S.normalReduction.neighborhood :=
      ⟨Completion.surfaceMap d p,S.normalReduction.contains_surface ⟨p,rfl⟩⟩
    ∃ sign : ℝ, (sign=1 ∨ sign= -1) ∧
      omega • originalAmbientEndResidueColumn S.completion S.bundle S.normalReduction side q
        firstUnit = diagonalColumn (omega*sign) := by
  let p := originalEndSurfaceAtTwo (d := d) side s
  let q : S.normalReduction.neighborhood :=
    ⟨Completion.surfaceMap d p,S.normalReduction.contains_surface ⟨p,rfl⟩⟩
  let T := originalEndResidueOperator S.completion S.bundle S.normalReduction side q
  have hq : q.val ∈ (originalAmbientEndFrame S.completion S.bundle side).baseSet :=
    originalEndSurfaceAtTwo_frame_mem S side s
  have hsq := originalEndResidueOperator_square S.completion S.bundle S.normalReduction side q hq
  have happ := actualNormalEndResidue_firstColumn_approx S hS hAb side s
  have hread := originalEndResidueOperator_readback S.completion S.bundle S.normalReduction
    side q hq firstUnit
  have happT : ∀ epsilon : ℝ, 0 < epsilon → ∃ (a : ℝ) (v : SU2Model),
      ‖v-T firstUnit‖ < epsilon ∧ ‖diagonalColumn a+omega • v‖ < epsilon := by
    rw [show T firstUnit=originalAmbientEndResidueColumn S.completion S.bundle
      S.normalReduction side q firstUnit from hread]
    exact happ
  have h := weighted_firstColumn_eigen_sign omega T hsq happT
  have hreadT : T firstUnit = originalAmbientEndResidueColumn S.completion S.bundle
      S.normalReduction side q firstUnit := hread
  simpa only [hreadT] using h

#print axioms originalEndResidueOperator_readback
#print axioms originalEndResidueOperator_square
#print axioms originalEndNormalCircle_frame_radius
#print axioms boundary_firstColumn
#print axioms actualNormalEndResidue_firstColumn_approx
#print axioms actualNormalEndResidue_firstColumn_sign
end KnotHolonomy.ContractRevision20261031.ActualNormalEndResidueEigenvalue
end

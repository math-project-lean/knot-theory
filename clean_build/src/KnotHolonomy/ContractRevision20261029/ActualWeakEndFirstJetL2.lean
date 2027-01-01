import KnotHolonomy.ContractRevision20261029.ActualEndTensorCoreLimit
import KnotHolonomy.ContractRevision20261029.ActualWeakCurvatureCovariantBianchi

set_option maxHeartbeats 8000000

set_option maxRecDepth 8192

/-! Actual L2 end components of the SAME weak curvature and its SAME
canonical first derivative, followed by the actual nonlinear Bianchi
source on the ORIGINAL product measure. This uses the proved original
H2/H1 realizations; no end regularity or Bianchi premise is added. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualWeakEndFirstJetL2
private theorem cyclic_rearrange {V : Type*} [AddCommGroup V]
    (x y z a b c : V) (h : (x+a)-(y+b)+(z+c) = 0) :
    a-b+c = -(x-y+z) := by
  apply eq_neg_iff_add_eq_zero.mpr
  calc
    _ = (x+a)-(y+b)+(z+c) := by abel
    _ = 0 := h

private theorem cyclic_norm_bound {V : Type*} [SeminormedAddCommGroup V]
    (a b c : V) (B : ℝ) (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ B) :
    ‖a-b+c‖ ≤ 3*B := by
  calc
    _ ≤ ‖a‖+‖b‖+‖c‖ := (norm_add_le _ _).trans (add_le_add (norm_sub_le a b) le_rfl)
    _ ≤ 3*B := by linarith

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeProductEndTangentBasis NativeProductEndAdjointFrame NativeProductEndSmoothOneForm
open NativeEndTranslation NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open ActualEndTensorReadout ActualEndTensorCoreLimit ActualWeakCurvatureFirstJet
open ActualWeakCurvatureCovariantBianchi ActualWeakEndProductEnergy

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

theorem actualWeakEndCurvatureComponent_memLp_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (index : Fin 2 → Fin 4) :
    MemLp (actualEndTensorComponent S
      (fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap) z0 side index) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) :=
  originalPhysical_endTensorComponent_memLp_two S hS 2 2
    (actualCurvatureSobolevTwo S hS hAbelian u) _
    (actualCurvatureSobolevTwo_realizes_regular S hS hAbelian u) z0 side index

theorem actualWeakEndCurvatureDerivativeComponent_memLp_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (index : Fin 3 → Fin 4) :
    MemLp (actualEndTensorComponent S
      (actualWeakCurvatureDerivative S hS hAbelian u) z0 side index) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  obtain ⟨v,hv⟩ := actualWeakCurvatureDerivative_exists_same_sobolev_one S hS hAbelian u
  exact originalPhysical_endTensorComponent_memLp_two S hS 3 1 v _ hv z0 side index

/-- Literal cyclic commutator of SAME canonical a and SAME regular F.
All triples, including the purely spatial scalar/divergence row, remain. -/
def actualEndBianchiCommutator
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (i j k : Fin 4) (p : NativeEndProduct K side) :
    SU2HilbertTrace.HilbertSU2 :=
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint S.completion side p
  let e := actualProductEndFrame S.completion nu z0 side (p.1.val,p.2) hp
  let a := canonicalBackground S hS u.val
  let F := actualRegularCurvature S hS u
  nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
    (actualCommutator (S.bundle.Fiber q) (a q (fun _ => e i)) (F q ![e j,e k]) -
      actualCommutator (S.bundle.Fiber q) (a q (fun _ => e j)) (F q ![e i,e k]) +
      actualCommutator (S.bundle.Fiber q) (a q (fun _ => e k)) (F q ![e i,e j]))

/-- The original physical AE Bianchi identity is transported to the
proved actual product measure, with every physical field identified. -/
theorem actualEndBianchiCommutator_eq_neg_firstJet_ae
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (i j k : Fin 4) :
    actualEndBianchiCommutator S hS u z0 side i j k =ᵐ[
        nativeProductEndTailMeasure K (nu : ℝ) side]
      -(actualEndTensorComponent (r := 3) S (actualWeakCurvatureDerivative S hS hAbelian u)
          z0 side ![i,j,k] -
        actualEndTensorComponent (r := 3) S (actualWeakCurvatureDerivative S hS hAbelian u)
          z0 side ![j,i,k] +
        actualEndTensorComponent (r := 3) S (actualWeakCurvatureDerivative S hS hAbelian u)
          z0 side ![k,i,j]) := by
  have hmp := nativeProductEndPoint_tail_measurePreserving S.completion nu S.metricData
    hS.metric S.measure hS.volume z0 side
  have ha := hmp.quasiMeasurePreserving.ae (ae_restrict_of_ae
    (actualRegularCurvature_covariant_bianchi_ae S hS hAbelian u))
  filter_upwards [ha] with p hpB
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint S.completion side p
  let e := actualProductEndFrame S.completion nu z0 side (p.1.val,p.2) hp
  let D := actualWeakCurvatureDerivative S hS hAbelian u
  let H := nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
  have hr (a b c : Fin 4) : actualEndTensorComponent S D z0 side ![a,b,c] p =
      H (D q ![e a,e b,e c]) := by
    change H (D q (fun l => e (![a,b,c] l))) = _
    apply congrArg (fun v => H (D q v))
    funext l
    fin_cases l <;> rfl
  have hb := congrArg H (hpB (e i) (e j) (e k))
  simp only [map_add,map_sub,map_zero] at hb
  change actualEndBianchiCommutator S hS u z0 side i j k p =
    -(actualEndTensorComponent S D z0 side ![i,j,k] p -
      actualEndTensorComponent S D z0 side ![j,i,k] p +
      actualEndTensorComponent S D z0 side ![k,i,j] p)
  rw [hr,hr,hr]
  unfold actualEndBianchiCommutator
  simp only [map_add,map_sub]
  exact cyclic_rearrange _ _ _ _ _ _ hb

/-- Genuine vector L2 of the nonlinear source follows from the same
weak derivative, including its vector measurability. -/
theorem actualEndBianchiCommutator_memLp_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (i j k : Fin 4) :
    MemLp (actualEndBianchiCommutator S hS u z0 side i j k) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  have hD := actualWeakEndCurvatureDerivativeComponent_memLp_two S hS hAbelian u z0 side
  exact (memLp_congr_ae
    (actualEndBianchiCommutator_eq_neg_firstJet_ae S hS hAbelian u z0 side i j k)).mpr
    (((hD ![i,j,k]).sub (hD ![j,i,k])).add (hD ![k,i,j])).neg

/-- Pointwise SAME aF bound, ready for the already proved genuine
L1-time/L2-space scalar envelope. -/
theorem actualEndBianchiCommutator_norm_le
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (i j k : Fin 4) (p : NativeEndProduct K side)
    (ht : 1 < p.2.val) :
    ‖actualEndBianchiCommutator S hS u z0 side i j k p‖ ≤
      384 * actualWeakBianchiEnvelope S hS u (nativeProductEndPoint S.completion side p) := by
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  have h1 := actualWeakEnd_bianchi_component_bound S hS u z0 side (p.1.val,p.2) hp ht i j k
  have h2 := actualWeakEnd_bianchi_component_bound S hS u z0 side (p.1.val,p.2) hp ht j i k
  have h3 := actualWeakEnd_bianchi_component_bound S hS u z0 side (p.1.val,p.2) hp ht k i j
  dsimp only at h1 h2 h3
  unfold actualEndBianchiCommutator
  rw [map_add,map_sub]
  have hn := cyclic_norm_bound _ _ _ _ h1 h2 h3
  simpa only [← mul_assoc,show (3 : ℝ) * 128 = 384 by norm_num,
    nativeProductEndPoint] using hn

#print axioms actualWeakEndCurvatureDerivativeComponent_memLp_two
#print axioms actualEndBianchiCommutator_eq_neg_firstJet_ae
#print axioms actualEndBianchiCommutator_memLp_two
end KnotHolonomy.ContractRevision20261029.ActualWeakEndFirstJetL2
end

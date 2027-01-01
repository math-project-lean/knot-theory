import DG07OriginalThomNormalization
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD08DG03

/-! The smooth orientation on the exact original double is recovered from
its same PD11 generator family and its signed GC01 transition laws. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open GC01 GC02 DG01 DG01.RationalCap

private def unitCalibration (a : ℝ) : ℤˣ := if a = 1 then 1 else -1
private theorem unitCalibration_real (a : ℝ) (ha : a^2 = 1) :
    ((unitCalibration a : ℤ) : ℝ) = a := by
  rcases sq_eq_one_iff.mp ha with h | h <;> norm_num [unitCalibration,h]

/-- The GC01 witness uses the same atlas as the actual PD11 orientation. -/
theorem originalDoubleManifold (x : TargetSpectralPoint)
    (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := (actualGC01Data x d n hn).atlas
    IsManifold DoubleModel ∞ (ActualAuxiliaryDouble x d n hn) := by
  have H := (actualGC01Data x d n hn).certificate
  unfold ActualDoubleCertificate at H
  dsimp only at H
  obtain ⟨_,_,_,_,_,_,_,_,_,hA,_⟩ := H
  exact hA

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

/-- The raw double-coordinate orientation is the same AD08 positive model
transported by the literal original tangent/normal coordinate splitting. -/
def originalDoubleModelOrientation : Orientation ℝ DoubleCoordinates (Fin 4) :=
  Orientation.map (Fin 4) tangentNormalSplit4.toLinearEquiv
    SourceActualCapTangentThomOfModel.capModelOrientation

def originalDoubleOrientationLift :
    letI := (actualGC01Data x d n hn).atlas
    TauCeti.Manifold.OrientationLift DoubleModel (ActualAuxiliaryDouble x d n hn) (Fin 4) := by
  letI := (actualGC01Data x d n hn).atlas
  let G := PD11.originalPhysicalGenerators x d n hn
  have law : ProducedGeneratorOrientationLaws x d n hn G (actualGC01Data x d n hn).atlas :=
    PD11.originalPhysicalOrientation x d n hn
  let J := Classical.choose law.1
  have hJ : ∀ p, G (J p) = chartAt DoubleCoordinates p := Classical.choose_spec law.1
  refine {
    modelOrientation := originalDoubleModelOrientation
    card_eq := by norm_num [DoubleCoordinates,Module.finrank_prod]
    sign := fun a p => unitCalibration
      (actualDoubleGeneratorCalibration x d n hn (J a) (G (J a) p.val))
    locallyConstant_sign := ?_
    compatible := ?_ }
  · intro a
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro p
    have hp : p.val ∈ (G (J a)).source := by rw [hJ]; exact p.property
    have hc : ContinuousAt (fun q : (chartAt DoubleCoordinates a).source => G (J a) q.val) p :=
      ((G (J a)).continuousOn.continuousAt ((G (J a)).open_source.mem_nhds hp)).comp
        continuous_subtype_val.continuousAt
    have he := law.2.2.1 (J a) (G (J a) p.val) ((G (J a)).map_source hp)
    filter_upwards [hc.tendsto.eventually he] with q hq
    exact congrArg unitCalibration hq
  · intro a b p ha hb
    have hpa : p ∈ (G (J a)).source := by rw [hJ]; exact ha
    have hpb : p ∈ (G (J b)).source := by rw [hJ]; exact hb
    have hpos := law.2.2.2 (J a) (J b) (G (J a) p)
      ⟨(G (J a)).map_source hpa, by
        change (G (J a)).symm (G (J a) p) ∈ (G (J b)).source
        rw [(G (J a)).left_inv hpa]
        exact hpb⟩
    change 0 < actualDoubleGeneratorCalibration x d n hn (J b)
      (G (J b) ((G (J a)).symm (G (J a) p))) *
      (fderiv ℝ (fun v => G (J b) ((G (J a)).symm v)) (G (J a) p)).det *
      actualDoubleGeneratorCalibration x d n hn (J a) (G (J a) p) at hpos
    rw [(G (J a)).left_inv hpa] at hpos
    rw [unitCalibration_real _ (law.2.1 _ _),unitCalibration_real _ (law.2.1 _ _)]
    have he : (fderivWithin ℝ
        (↑(extChartAt DoubleModel b) ∘ ↑(extChartAt DoubleModel a).symm)
        (range (DoubleModel : DoubleCoordinates → DoubleCoordinates))
        (extChartAt DoubleModel a p)).det =
        (fderiv ℝ (fun v => G (J b) ((G (J a)).symm v)) (G (J a) p)).det := by
      simp [DoubleModel,extChartAt,OpenPartialHomeomorph.extend,
        ModelWithCorners.toPartialEquiv,Function.comp_def,←hJ]
    rw [he]
    nlinarith [hpos]

def originalDoubleSmoothOrientation :
    letI := (actualGC01Data x d n hn).atlas
    TauCeti.Manifold.Orientation DoubleModel (ActualAuxiliaryDouble x d n hn) (Fin 4) := by
  letI := (actualGC01Data x d n hn).atlas
  exact TauCeti.Manifold.Orientation.mk (originalDoubleOrientationLift x d n hn)

theorem originalDoubleCorrectedOrientationAt (p : ActualAuxiliaryDouble x d n hn) :
    letI := (actualGC01Data x d n hn).atlas
    letI := originalDoubleManifold x d n hn
    let law := PD11.originalPhysicalOrientation x d n hn
    let J := Classical.choose law.1
    let a := actualDoubleGeneratorCalibration x d n hn (J p)
      (PD11.originalPhysicalGenerators x d n hn (J p) p)
    Orientation.map (Fin 4)
      (PD05.actualPointOrientationCorrectionIso a (law.2.1 _ _)).toLinearEquiv
      ((originalDoubleSmoothOrientation x d n hn).toVectorBundleOrientation p) =
        originalDoubleModelOrientation := by
  letI := (actualGC01Data x d n hn).atlas
  letI := originalDoubleManifold x d n hn
  let law := PD11.originalPhysicalOrientation x d n hn
  let J := Classical.choose law.1
  let a := actualDoubleGeneratorCalibration x d n hn (J p)
    (PD11.originalPhysicalGenerators x d n hn (J p) p)
  have ha : a^2 = 1 := law.2.1 _ _
  let C := PD05.actualPointOrientationCorrectionIso a ha
  change Orientation.map (Fin 4) C.toLinearEquiv
    ((originalDoubleOrientationLift x d n hn).orientationAt p) = originalDoubleModelOrientation
  rw [TauCeti.Manifold.OrientationLift.orientationAt_eq,
    TauCeti.Manifold.OrientationLift.chartOrientation_eq_ite]
  change Orientation.map (Fin 4) C.toLinearEquiv
    (if unitCalibration a = 1 then originalDoubleModelOrientation else -originalDoubleModelOrientation) =
      originalDoubleModelOrientation
  have rank : Fintype.card (Fin 4) = Module.finrank ℝ DoubleCoordinates := by
    simp [DoubleCoordinates,Module.finrank_prod]
  have hd : 0 < C.toLinearEquiv.toLinearMap.det * a :=
    PD05.actualPointOrientationCorrection_det_pos a ha
  rcases sq_eq_one_iff.mp ha with hp | hn'
  · have hu : unitCalibration a = 1 := by simp [unitCalibration,hp]
    rw [if_pos hu]
    apply (Orientation.map_eq_iff_det_pos _ _ rank).mpr
    simpa [hp] using hd
  · have hu : unitCalibration a ≠ 1 := by norm_num [unitCalibration,hn']
    rw [if_neg hu,Orientation.map_neg]
    have hm : Orientation.map (Fin 4) C.toLinearEquiv originalDoubleModelOrientation =
        -originalDoubleModelOrientation := by
      apply (Orientation.map_eq_neg_iff_det_neg _ _ rank).mpr
      have hneg : 0 < -C.toLinearEquiv.toLinearMap.det := by simpa [hn'] using hd
      exact neg_pos.mp hneg
    rw [hm]
    exact neg_neg originalDoubleModelOrientation

#print axioms originalDoubleCorrectedOrientationAt


#print axioms originalDoubleManifold
#print axioms originalDoubleOrientationLift
#print axioms originalDoubleSmoothOrientation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03

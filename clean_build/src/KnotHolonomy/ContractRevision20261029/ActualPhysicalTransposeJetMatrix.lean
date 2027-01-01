import KnotHolonomy.ContractRevision20261029.ActualEndTestTransposeFirstJet
import KnotHolonomy.ContractRevision20261029.ActualCoulombCoordinateSymbol
import KnotHolonomy.ContractRevision20261029.ActualEndSignedL2Readback

set_option maxHeartbeats 8000000

set_option maxRecDepth 8192

/-! The genuine physical transpose has the exact finite transpose matrix
of the original positive-trace/doubled-selfdual rows. The scalar input
sign, actual orientation, minus time derivative and ordered first-jet
slots are explicit. All identities concern the same smooth test jet. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualPhysicalTransposeJetMatrix
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFirstJetCurvature NativeWeakCurvatureConstruction
open NativeProductEndSmoothOneForm NativeProductEndAdjointFrame NativeEndTranslation
open NativeEndParameterGeometry NativeProductEndTangentBasis NativeReferenceCurvatureFromSolution
open KnotHolonomy.ContractRevision20261021.ActualProductEndTrace
open KnotHolonomy.ContractRevision20261021.ActualProductEndTargetNormalization
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualPhysicalEndTranspose ActualPhysicalEndWeakTest ActualEndTestTransposeFirstJet
open ActualEndSignedL2Readback ActualSeamOrientationMatching ActualCoulombCoordinateSymbol

section Algebra
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

def actualProductPositiveJetRows (sigma : ℝ) (J : Fin 4 → Fin 4 → W) : Fin 4 → W :=
  ![sigma • (J 0 0 + J 1 1 + J 2 2 + J 3 3),
    J 0 1 - J 1 0 + sigma • (J 2 3 - J 3 2),
    J 0 2 - J 2 0 + sigma • (J 3 1 - J 1 3),
    J 0 3 - J 3 0 + sigma • (J 1 2 - J 2 1)]

def actualProductTransposeJetRows (sigma : ℝ) (J : Fin 4 → Fin 4 → W) : Fin 4 → W :=
  ![sigma • (-J 0 0 + J 1 1 + J 2 2 + J 3 3),
    -J 0 1 - J 1 0 + sigma • (J 2 3 - J 3 2),
    -J 0 2 - J 2 0 + sigma • (J 3 1 - J 1 3),
    -J 0 3 - J 3 0 + sigma • (J 1 2 - J 2 1)]

theorem actualProductTransposeJetRows_eq (sigma : ℝ) (J : Fin 4 → Fin 4 → W) :
    actualProductTransposeJetRows sigma J = actualProductPositiveJetRows sigma J -
      (2 : ℝ) • Fin.cases (sigma • J 0 0) (fun i => J 0 i.succ) := by
  have hcases : Fin.cases (sigma • J 0 0) (fun i : Fin 3 => J 0 i.succ) =
      ![sigma • J 0 0,J 0 1,J 0 2,J 0 3] := by
    funext i
    fin_cases i <;> rfl
  rw [hcases]
  funext i
  fin_cases i <;> simp [actualProductTransposeJetRows,actualProductPositiveJetRows,
    Pi.sub_apply,Pi.smul_apply,smul_add,smul_neg,two_smul] <;> abel

/-- Positive trace and original selfdual coefficients. Multiplication of
the scalar equation by -1 recovers the retained Coulomb coefficient. -/
def actualPhysicalCoulombCoefficient (sigma : ℝ) (r j d : Fin 4) : ℝ :=
  (if r = 0 then -1 else 1) * actualCoulombRealCoefficient sigma r j d

theorem actualProductTransposeJetRows_matrix (sigma : ℝ) (hsigma : sigma*sigma=1)
    (J : Fin 4 → Fin 4 → W) (i : Fin 4) :
    (if i = 0 then sigma else 1) • actualProductTransposeJetRows sigma J i =
      -(∑ r : Fin 4, ∑ d : Fin 4, actualPhysicalCoulombCoefficient sigma r i d • J d r) := by
  fin_cases i <;>
    simp [actualProductTransposeJetRows,actualPhysicalCoulombCoefficient,
      actualCoulombRealCoefficient,Fin.sum_univ_succ,smul_smul,hsigma,smul_add,smul_neg,smul_sub] <;> abel
end Algebra

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z₀ : Circle) (side : Bool) (a : CovariantTensor S.bundle 1)

def actualEndFirstJetArray (p : NativeEndProduct K side) (i j : Fin 4) : HilbertSU2 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  exact nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
    (actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis a
      (ASDGeometry.endPoint S.completion side (p.1.val,p.2) hp)
      ![actualProductEndFrame S.completion nu z₀ side (p.1.val,p.2) hp i,
        actualProductEndFrame S.completion nu z₀ side (p.1.val,p.2) hp j])

include hS in
theorem actualPhysicalSmoothRows_jet_matrix
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualEndPhysicalSmoothRows S.bundle S.adjoint nu z₀ S.metricData S.reference S.nativeAdjoint
      side a ha p = WithLp.toLp 2
        (actualProductPositiveJetRows (if side then 1 else -1) (actualEndFirstJetArray S z₀ side a p)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := ASDGeometry.endPoint S.completion side (p.1.val,p.2) hp
  let e := actualProductEndFrame S.completion nu z₀ side (p.1.val,p.2) hp
  let T := actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis a
  let F := nativeCartanForm S.bundle S.adjoint S.reference S.nativeAdjoint a ha
  have hsign := actualProductEndOrientationSign_value disk S.completion nu hS.metric.1 z₀ side
    (p.1.val,p.2) hp
  have htrace := actualMetricTrace_productEndFrame S.completion nu z₀ side (p.1.val,p.2) hp
    S.metricData hS.metric ht (T q)
  have hF : F = fun x => antisymmetricDerivative (S.bundle.Fiber x) (T x) :=
    nativeCartanForm_eq_firstJet_antisymmetric S.bundle S.adjoint S.reference S.nativeAdjoint
      S.metricData.metric a ha
  have hH := actualHodgeAt_productEndFrame S.completion nu z₀ side (p.1.val,p.2) hp
    S.metricData hS.metric ht (F q)
  rw [hsign] at hH
  have hsp (r : Fin 3) :
      nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
        ((2 : ℝ) • (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q) ![e 0,e r.succ]) =
      actualProductPositiveJetRows (if side then 1 else -1) (actualEndFirstJetArray S z₀ side a p) r.succ := by
    change nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
      ((2 : ℝ) • ((1/2 : ℝ) • (F q ![e 0,e r.succ] +
        (ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q)) ![e 0,e r.succ]))) = _
    rw [smul_smul,show (2 : ℝ)*(1/2)=1 by norm_num,one_smul]
    have hh := congrFun hH (r.castLE (by decide : 3 ≤ 6))
    fin_cases r
    all_goals
      norm_num [actualTwoFormFrameCoefficient,ASDGeometry.complementaryPair,
        ASDGeometry.pairFirst,ASDGeometry.pairSecond] at hh
      dsimp only [q,e] at hh ⊢
      norm_num only [Fin.succ_mk]
      erw [hh,hF]
      cases side <;>
        simp [antisymmetricDerivative_apply,actualProductPositiveJetRows,actualEndFirstJetArray,T,q,e]
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun r => ?_) i
  · change actualProductEndOrientationSign S.completion nu z₀ side (p.1.val,p.2) hp •
      nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
        (∑ i : Fin 4, T q ![metricFrame S.metricData.metric q i,metricFrame S.metricData.metric q i]) = _
    rw [hsign,htrace,map_sum]
    simp [actualProductPositiveJetRows,actualEndFirstJetArray,Fin.sum_univ_succ,add_assoc,T,q,e]
  · exact hsp r

theorem actualPhysicalTranspose_jet_matrix
    (anchor : physicalEndOpen S.completion side)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
    (hCend : C ⊆ physicalEndOpen S.completion side) (hsupp : ∀ q, q ∉ C → a q = 0)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualPhysicalEndTestTranspose S hS z₀ side anchor a ha C hC hCend hsupp p =
      WithLp.toLp 2 (actualProductTransposeJetRows (if side then 1 else -1)
        (actualEndFirstJetArray S z₀ side a p)) := by
  rw [actualPhysicalEndTestTranspose_eq_firstJet nu S hS z₀ side anchor a ha C hC hCend hsupp p ht,
    actualPhysicalSmoothRows_jet_matrix S hS z₀ side a ha p ht,actualProductTransposeJetRows_eq]
  rfl

#print axioms actualProductTransposeJetRows_matrix
#print axioms actualPhysicalSmoothRows_jet_matrix
#print axioms actualPhysicalTranspose_jet_matrix
end KnotHolonomy.ContractRevision20261029.ActualPhysicalTransposeJetMatrix
end

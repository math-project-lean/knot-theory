import KnotHolonomy.ProofExecution20261113.OriginalASDSourceAndSelfDualTargetHaveTheirExactClosedCarriers
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open scoped Topology ContDiff Manifold BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 30000
set_option maxHeartbeats 120000000
set_option synthInstance.maxHeartbeats 900000
open scoped Matrix
open private actual_hodge_at_add actual_hodge_at_smul from
  KnotHolonomy.ProofExecution20261113.OriginalASDSourceAndSelfDualTargetHaveTheirExactClosedCarriers

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoRotatedPhysicalRowsFormAClosedPointwiseRelation

universe u

/-- Only real linearity of the inclusion and of each fixed endomorphism is used. -/
private theorem rotationLaws
    {U V : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    (op : U →L[ℝ] V →L[ℝ] V) (j : U) :
    let R := fun (x z : U) => ∀ t : V, (2 : ℂ) • op z t =
      (op x t - op x (op j t)) + (op j (op x t) - op j (op x (op j t)))
    R 0 0 ∧
      (∀ x z y w, R x z → R y w → R (x + y) (z + w)) ∧
      (∀ (c : ℝ) x z, R x z → R (c • x) (c • z)) := by
  intro R
  refine ⟨?_, ?_, ?_⟩
  · intro t
    simp
  · intro x z y w hx hy t
    simp only [map_add, _root_.add_apply, smul_add, hx t, hy t]
    abel
  · intro c x z hx t
    have h := hx t
    rw [two_smul ℂ] at h
    rw [two_smul ℂ, map_smul, map_smul]
    simp only [_root_.smul_apply, map_smul]
    exact (smul_add c (op z t) (op z t)).symm.trans
      ((congrArg (c • ·) h).trans (by rw [smul_add, smul_sub, smul_sub]))

theorem the_two_rotated_physical_rows_form_a_closed_pointwise_relation :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let E := S.bundle
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    ∀ j : ASDAdjoint.CovariantTensor E 0,
      let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
        let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
        ∀ t : E.Fiber q, (2 : ℂ) • op z t =
          (op x t - op x (op (j q 0) t)) +
            (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))
      let pair := fun (q : P) (a : ASDAdjoint.CovariantTensor E 0)
          (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) =>
        (WithLp.toLp 2
          (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            (p := 0) ad g q ASDDomains.coefficientBasis (a q),
           CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            (p := 2) ad g q ASDDomains.coefficientBasis
            ((1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)).toContinuousMultilinearMap) :
              NativePointRows)
      ∀ q : P, ∃ W : Submodule ℝ (NativePointRows × NativePointRows),
        IsClosed (W : Set (NativePointRows × NativePointRows)) ∧ ∀ y y', (y,y') ∈ W ↔
          ∃ (a a' : ASDAdjoint.CovariantTensor E 0)
            (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
            y = pair q a F ∧ y' = pair q a' F' ∧
            rot q (a q 0) (a' q 0) ∧ ∀ v w, rot q (F ![v,w]) (F' ![v,w]) := by
  intro K disk ν omega S G P E g ad j rot pair q
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let A := ASDAdjoint.CovariantTensor E 0
  let D := TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q
  have laws : rot q 0 0 ∧
      (∀ x z y w, rot q x z → rot q y w → rot q (x + y) (z + w)) ∧
      (∀ (c : ℝ) x z, rot q x z → rot q (c • x) (c • z)) :=
    rotationLaws (ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)) (j q 0)
  obtain ⟨hzero, hadd, hsmul⟩ := laws
  let liftAt (F : D) : ASDClosedGraph.TwoForm E := Pi.single q F
  have hlift (F : D) : liftAt F q = F := by simp only [liftAt, Pi.single_eq_same]
  have hAdd (F H : D) : ASDGeometry.hodgeAt G g q (F + H) =
      ASDGeometry.hodgeAt G g q F + ASDGeometry.hodgeAt G g q H := by
    have h := actual_hodge_at_add S q (liftAt F) (liftAt H)
    rw [hlift, hlift] at h
    exact h
  have hSmul (c : ℝ) (F : D) : ASDGeometry.hodgeAt G g q (c • F) =
      c • ASDGeometry.hodgeAt G g q F := by
    have h := actual_hodge_at_smul S q c (liftAt F)
    rw [hlift] at h
    exact h
  let proj (F : D) := (1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)
  have projAdd (F H : D) : proj (F + H) = proj F + proj H := by
    unfold proj
    rw [hAdd, add_add_add_comm F H, smul_add]
  have projSmul (c : ℝ) (F : D) : proj (c • F) = c • proj F := by
    unfold proj
    rw [hSmul]
    exact (congrArg (fun Z : D => (1 / 2 : ℝ) • Z)
      (smul_add c F (ASDGeometry.hodgeAt G g q F)).symm).trans
        (smul_comm (1 / 2 : ℝ) c (F + ASDGeometry.hodgeAt G g q F))
  let L₀ := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
    (p := 0) ad g q ASDDomains.coefficientBasis
  let L₂ := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
    (p := 2) ad g q ASDDomains.coefficientBasis
  have readPair (a : A) (F : D) :
      pair q a F = WithLp.toLp 2 (L₀ (a q), L₂ (proj F).toContinuousMultilinearMap) := rfl
  have pairAdd (a b : A) (F H : D) :
      pair q (a + b) (F + H) = pair q a F + pair q b H := by
    simp only [readPair, projAdd, ← WithLp.toLp_add, Prod.mk_add_mk]
    exact congrArg (WithLp.toLp 2) (congrArg₂ Prod.mk
      (L₀.map_add (a q) (b q))
      (L₂.map_add (proj F).toContinuousMultilinearMap (proj H).toContinuousMultilinearMap))
  have pairSmul (c : ℝ) (a : A) (F : D) :
      pair q (c • a) (c • F) = c • pair q a F := by
    simp only [readPair, projSmul, ← WithLp.toLp_smul, Prod.smul_mk]
    exact congrArg (WithLp.toLp 2) (congrArg₂ Prod.mk
      (L₀.map_smul c (a q))
      (L₂.map_smul c (proj F).toContinuousMultilinearMap))
  have pairZero : pair q 0 0 = 0 := by
    exact (congrArg₂ (pair q) (zero_smul ℝ (0 : A)).symm
      (zero_smul ℝ (0 : D)).symm).trans
        ((pairSmul 0 0 0).trans (zero_smul ℝ (pair q 0 0)))
  let C : Set (NativePointRows × NativePointRows) :=
    {y | ∃ (a a' : A) (F F' : D),
      y.1 = pair q a F ∧ y.2 = pair q a' F' ∧
      rot q (a q 0) (a' q 0) ∧ ∀ v w, rot q (F ![v,w]) (F' ![v,w])}
  have zeroC : (0 : NativePointRows × NativePointRows) ∈ C := by
    exact ⟨0, 0, 0, 0, pairZero.symm, pairZero.symm, hzero, fun _ _ => hzero⟩
  have addC : ∀ {x y}, x ∈ C → y ∈ C → x + y ∈ C := by
    rintro x y ⟨a, a', F, F', hx, hx', ha, hF⟩ ⟨b, b', H, H', hy, hy', hb, hH⟩
    refine ⟨a + b, a' + b', F + H, F' + H', ?_, ?_, ?_, ?_⟩
    · exact (congrArg₂ (· + ·) hx hy).trans (pairAdd a b F H).symm
    · exact (congrArg₂ (· + ·) hx' hy').trans (pairAdd a' b' F' H').symm
    · exact hadd _ _ _ _ ha hb
    · intro v w
      exact hadd _ _ _ _ (hF v w) (hH v w)
  have smulC : ∀ (c : ℝ) {x}, x ∈ C → c • x ∈ C := by
    rintro c x ⟨a, a', F, F', hx, hx', ha, hF⟩
    refine ⟨c • a, c • a', c • F, c • F', ?_, ?_, ?_, ?_⟩
    · exact (congrArg (c • ·) hx).trans (pairSmul c a F).symm
    · exact (congrArg (c • ·) hx').trans (pairSmul c a' F').symm
    · exact hsmul c _ _ ha
    · intro v w
      exact hsmul c _ _ (hF v w)
  let W : Submodule ℝ (NativePointRows × NativePointRows) :=
    { carrier := C
      zero_mem' := zeroC
      add_mem' := addC
      smul_mem' := smulC }
  exact ⟨W, W.closed_of_finiteDimensional, fun _ _ => Iff.rfl⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let E := S.bundle
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    ∀ j : ASDAdjoint.CovariantTensor E 0,
      let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
        let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
        ∀ t : E.Fiber q, (2 : ℂ) • op z t =
          (op x t - op x (op (j q 0) t)) +
            (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))
      let pair := fun (q : P) (a : ASDAdjoint.CovariantTensor E 0)
          (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) =>
        (WithLp.toLp 2
          (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            (p := 0) ad g q ASDDomains.coefficientBasis (a q),
           CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            (p := 2) ad g q ASDDomains.coefficientBasis
            ((1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)).toContinuousMultilinearMap) :
              NativePointRows)
      ∀ q : P, ∃ W : Submodule ℝ (NativePointRows × NativePointRows),
        IsClosed (W : Set (NativePointRows × NativePointRows)) ∧ ∀ y y', (y,y') ∈ W ↔
          ∃ (a a' : ASDAdjoint.CovariantTensor E 0)
            (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
            y = pair q a F ∧ y' = pair q a' F' ∧
            rot q (a q 0) (a' q 0) ∧ ∀ v w, rot q (F ![v,w]) (F' ![v,w]) := the_two_rotated_physical_rows_form_a_closed_pointwise_relation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoRotatedPhysicalRowsFormAClosedPointwiseRelation

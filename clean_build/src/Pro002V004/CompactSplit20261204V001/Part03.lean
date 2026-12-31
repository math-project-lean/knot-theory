import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDAxisBodyPatchesHaveTheirSameActualNormalizedAtoms
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisPacket
import Pro002V004.OriginalActualBodyHigherAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeClosureAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeFirstReturnAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AffineSmoothOrderedReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomTensorFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherLiteralLpReadRestriction
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyPrimalBootstrapsOnItsSameNestedCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryPhysicalSourceRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinarySourceWeakReads
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryActualRowsAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTargetWeakForcing
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeProjectionRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryGivenCellRefinement
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinarySquareRefinement
import Pro002V004.OriginalHigherNativeClosedGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherSameSolutionLift
import Pro002V004.OriginalEndNativeTimeReferenceAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyAtomsGiveTheSameFinitePhysicalSquareAtlas
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002WeightContract
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Realizations
import Pro002V004.CompactSplit20261204V001.Part02

/- Exact current V004 provider body; ordinary full-kernel validation required. -/
section CompactLocalReferenceProofUnit2
section OrdinaryLocalProofUnit2
noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
open OriginalASDRegularSourcePRO002HigherLiteralLpReadRestriction
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
open private weak_add from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyPrimalBootstrapsOnItsSameNestedCutoffs
open private measurable_chart_piecewise from
  KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedRegularEndHasTheSameFullReadAndOrderedWeakJets
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryLocalTargetWeakForcing
universe u

/-- A local equality of the actual native target zero rows suffices for the
same original high forcing weak jets. The given low read is identified by
its measured affine native zero read on this physical patch; no global
equation outside the patch or new higher target carrier is assumed. -/
theorem same_original_higher_target_components_have_the_same_local_physical_forcing :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Aref := S.reference.val.val;
  let vol := (volume : Measure (Model 4));
  let V := Model 4;
  let b := stdOrthonormalBasis ℝ ad;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P, 0 < S.weight q) →
  ∀ (a₀ : P) (L : V ≃L[ℝ] V) (Uhat O : Set V),
    let c := extChartAt (𝓡 4) a₀;
    let coord := fun x : V => c a₀ + L x;
    let qMap := fun x : V => c.symm (coord x);
    let U := AdjointTensorChartReadout.chartDomain E J a₀;
    let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
    let ρ := fun x : V => jac * AdjointCoordinateDensity.density G g a₀ (coord x);
    let ΩO := c.source ∩ c ⁻¹' (coord '' O);
    let flat := vol.restrict O;
    let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
    IsOpen Uhat → IsOpen O → IsCompact (closure O) → closure O ⊆ Uhat →
    Uhat ⊆ coord ⁻¹' U →
    ContDiffOn ℝ ∞ ρ Uhat → (∀ x ∈ Uhat, 0 < ρ x) →
    Measure.map qMap phys = μ.restrict ΩO →
    let dir := fun (x : V) (i : Fin 4) => mfderiv (𝓘(ℝ, V)) (𝓡 4) qMap x (d i);
    let fiber := fun x : V =>
      (trivializationAt ad (ASDAdjoint.Fiber E) a₀).continuousLinearMapAt ℝ (qMap x);
    let lit := fun (p : ℕ) (T : ASDAdjoint.CovariantTensor E p) (z : V) =>
      (WithLp.toLp 2 (fun i : TensorHSReadout.Index 4 (Module.finrank ℝ ad) p =>
        b.repr (fiber z (T (qMap z) (fun j => dir z (i.1 j)))) i.2) : FullRead p);
    ∀ (hcolor : Module.finrank ℝ ad = 3)
      (TY : Submodule ℝ (ASDLinearization.TargetSpace μ 1))
      (hTY : (TY : Set _) = ASDLinearization.TargetSet E J S.atlas g μ S.reference Dref 1)
      (Rlow : TY →L[ℝ] Lp Twelve 2 flat),
      (∀ (b0 : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 0)
        (b2 : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 2 0) (y : TY),
        y.val = WithLp.toLp 2
          (ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 0 b0,
           ASDDomains.jetMap E J S.atlas g μ Aref Dref 2 0 b2) →
        (fun z => Rlow y z) =ᵐ[flat] fun z =>
          scalarReadTwelve hcolor (lit 0 b0.val.val z) +
            twoReadTwelve hcolor (lit 2 b2.val.val z)) →
      ∀ (k : ℕ)
        (f0 : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k)
        (f2 : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 2 k) (y : TY),
        ((fun q => WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 q,
            (WithLp.ofLp y.val).2 0 q)) =ᵐ[μ.restrict ΩO]
          fun q => WithLp.toLp 2 (f0.val 0 q,f2.val 0 q)) →
        ∃ jets : List (Fin 4) → Lp Twelve 2 flat,
          OrderedWeakJets O k jets ∧ jets [] = Rlow y := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Dref μ ad hGeom
  intro Aref vol V b d hWeight hWeightPos a₀ L Uhat O c coord qMap U jac ρ ΩO flat phys
  intro hUhat hO hCompact hClosure hChartSub hρ hρpos hMeasured dir fiber
    lit hcolor TY hTY Rlow hRlow k f0 f2 y hy
  let Xlo (p : ℕ) := originalNativeSobolevSubmodule S p 0
  let Xhi (p : ℕ) := originalNativeSobolevSubmodule S p k
  have hlo (p : ℕ) := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p 0
  have hhi (p : ℕ) := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k
  let down (p : ℕ) : Xhi p →L[ℝ] Xlo p :=
    ((actualOriginalJetRestriction S p 0 k (Nat.zero_le k)).comp (Xhi p).subtypeL).codRestrict
      (Xlo p) (fun x => by
        change actualOriginalJetRestriction S p 0 k (Nat.zero_le k) x.val ∈ (Xlo p : Set _)
        apply Eq.mpr (congrArg (fun A : Set (ASDDomains.JetSpace S.measure p 0) =>
          actualOriginalJetRestriction S p 0 k (Nat.zero_le k) x.val ∈ A) (hlo p))
        apply actual_original_jet_restriction_maps_sobolev_set S p 0 k (Nat.zero_le k)
        exact Eq.mp (congrArg (fun A : Set (ASDDomains.JetSpace S.measure p k) =>
          x.val ∈ A) (hhi p)) x.property)
  have hdown (p : ℕ) (x : Xhi p) :
      (down p x).val = actualOriginalJetRestriction S p 0 k (Nat.zero_le k) x.val := rfl
  let Y0 : TY →L[ℝ] Xlo 0 :=
    ((actualOriginalTargetScalarJetProjection S 1).comp TY.subtypeL).codRestrict (Xlo 0)
      (fun y => by
        change (WithLp.ofLp y.val).1 ∈ (Xlo 0 : Set _)
        apply Eq.mpr (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 0 0) =>
          (WithLp.ofLp y.val).1 ∈ A) (hlo 0))
        apply actual_original_target_scalar_jet_mem_sobolev_set S 1 y.val
        exact Eq.mp (congrArg (fun A : Set (ASDLinearization.TargetSpace S.measure 1) =>
          y.val ∈ A) hTY) y.property)
  let Y2 : TY →L[ℝ] Xlo 2 :=
    ((actualOriginalTargetTwoFormJetProjection S 1).comp TY.subtypeL).codRestrict (Xlo 2)
      (fun y => by
        change (WithLp.ofLp y.val).2 ∈ (Xlo 2 : Set _)
        apply Eq.mpr (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 2 0) =>
          (WithLp.ofLp y.val).2 ∈ A) (hlo 2))
        apply actual_original_target_two_form_jet_mem_sobolev_set S 1 y.val
        exact Eq.mp (congrArg (fun A : Set (ASDLinearization.TargetSpace S.measure 1) =>
          y.val ∈ A) hTY) y.property)
  have compactPacketP03L216 :=
    OriginalASDRegularSourcePRO002HigherOrdinaryNativeWeakReads.the_same_actual_ordinary_body_chart_reads_every_native_order_and_tensor_rank
      S hGeom hWeight hWeightPos a₀ L Uhat O hUhat hO hCompact hClosure hChartSub hρ hρpos hMeasured
        0 0 (Xlo 0) (hlo 0)
  -- BEGIN SAME_PACKET_CANDIDATE P03L216
  run_tac do
    let names : Array Lean.Name := #[`D00, `ch00, `r00, `hD00, `hch00, `hz00, `hb00, `hc00, `hw00, `hp00]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP03L216).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P03L216_{i}"
        let h := Lean.mkFVar cursor
        let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
        if i + 1 == names.size then
          let (hid, g1) ← goal.note name h (some ty)
          pure (g1, hid)
        else if ty.isAppOfArity ``_root_.Exists 2 then
          let a := ty.getAppArgs[0]!
          let pred := ty.getAppArgs[1]!
          let u ← Lean.Meta.getLevel a
          let val := Lean.mkAppN (Lean.mkConst ``Classical.choose [u]) #[a, pred, h]
          let (xid, g1) ← (← goal.define name a val).intro1P
          g1.withContext do
            let tail := (Lean.mkApp pred (Lean.mkFVar xid)).headBeta
            let spec := Lean.mkAppN (Lean.mkConst ``Classical.choose_spec [u]) #[a, pred, h]
            let (hid, g2) ← g1.note tailName spec (some tail)
            pure (g2, hid)
        else if ty.isAppOfArity ``And 2 then
          let a := ty.getAppArgs[0]!
          let c := ty.getAppArgs[1]!
          let left := Lean.mkAppN (Lean.mkConst ``And.left) #[a, c, h]
          let right := Lean.mkAppN (Lean.mkConst ``And.right) #[a, c, h]
          let (_, g1) ← goal.note name left (some a)
          let (hid, g2) ← g1.note tailName right (some c)
          pure (g2, hid)
        else
          Lean.throwError "Unexpected same-packet output at {name}: {ty}"
      goal := nextGoal
      cursor := nextCursor
    Lean.Elab.Tactic.replaceMainGoal [goal]
  -- END SAME_PACKET_CANDIDATE P03L216
  have compactPacketP03L220 :=
    OriginalASDRegularSourcePRO002HigherOrdinaryNativeWeakReads.the_same_actual_ordinary_body_chart_reads_every_native_order_and_tensor_rank
      S hGeom hWeight hWeightPos a₀ L Uhat O hUhat hO hCompact hClosure hChartSub hρ hρpos hMeasured
        2 0 (Xlo 2) (hlo 2)
  -- BEGIN SAME_PACKET_CANDIDATE P03L220
  run_tac do
    let names : Array Lean.Name := #[`D20, `ch20, `r20, `hD20, `hch20, `hz20, `hb20, `hc20, `hw20, `hp20]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP03L220).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P03L220_{i}"
        let h := Lean.mkFVar cursor
        let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
        if i + 1 == names.size then
          let (hid, g1) ← goal.note name h (some ty)
          pure (g1, hid)
        else if ty.isAppOfArity ``_root_.Exists 2 then
          let a := ty.getAppArgs[0]!
          let pred := ty.getAppArgs[1]!
          let u ← Lean.Meta.getLevel a
          let val := Lean.mkAppN (Lean.mkConst ``Classical.choose [u]) #[a, pred, h]
          let (xid, g1) ← (← goal.define name a val).intro1P
          g1.withContext do
            let tail := (Lean.mkApp pred (Lean.mkFVar xid)).headBeta
            let spec := Lean.mkAppN (Lean.mkConst ``Classical.choose_spec [u]) #[a, pred, h]
            let (hid, g2) ← g1.note tailName spec (some tail)
            pure (g2, hid)
        else if ty.isAppOfArity ``And 2 then
          let a := ty.getAppArgs[0]!
          let c := ty.getAppArgs[1]!
          let left := Lean.mkAppN (Lean.mkConst ``And.left) #[a, c, h]
          let right := Lean.mkAppN (Lean.mkConst ``And.right) #[a, c, h]
          let (_, g1) ← goal.note name left (some a)
          let (hid, g2) ← g1.note tailName right (some c)
          pure (g2, hid)
        else
          Lean.throwError "Unexpected same-packet output at {name}: {ty}"
      goal := nextGoal
      cursor := nextCursor
    Lean.Elab.Tactic.replaceMainGoal [goal]
  -- END SAME_PACKET_CANDIDATE P03L220
  have compactPacketP03L224 :=
    OriginalASDRegularSourcePRO002HigherOrdinaryNativeWeakReads.the_same_actual_ordinary_body_chart_reads_every_native_order_and_tensor_rank
      S hGeom hWeight hWeightPos a₀ L Uhat O hUhat hO hCompact hClosure hChartSub hρ hρpos hMeasured
        0 k (Xhi 0) (hhi 0)
  -- BEGIN SAME_PACKET_CANDIDATE P03L224
  run_tac do
    let names : Array Lean.Name := #[`D0k, `ch0k, `r0k, `hD0k, `hch0k, `hz0k, `hb0k, `hc0k, `hw0k, `hp0k]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP03L224).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P03L224_{i}"
        let h := Lean.mkFVar cursor
        let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
        if i + 1 == names.size then
          let (hid, g1) ← goal.note name h (some ty)
          pure (g1, hid)
        else if ty.isAppOfArity ``_root_.Exists 2 then
          let a := ty.getAppArgs[0]!
          let pred := ty.getAppArgs[1]!
          let u ← Lean.Meta.getLevel a
          let val := Lean.mkAppN (Lean.mkConst ``Classical.choose [u]) #[a, pred, h]
          let (xid, g1) ← (← goal.define name a val).intro1P
          g1.withContext do
            let tail := (Lean.mkApp pred (Lean.mkFVar xid)).headBeta
            let spec := Lean.mkAppN (Lean.mkConst ``Classical.choose_spec [u]) #[a, pred, h]
            let (hid, g2) ← g1.note tailName spec (some tail)
            pure (g2, hid)
        else if ty.isAppOfArity ``And 2 then
          let a := ty.getAppArgs[0]!
          let c := ty.getAppArgs[1]!
          let left := Lean.mkAppN (Lean.mkConst ``And.left) #[a, c, h]
          let right := Lean.mkAppN (Lean.mkConst ``And.right) #[a, c, h]
          let (_, g1) ← goal.note name left (some a)
          let (hid, g2) ← g1.note tailName right (some c)
          pure (g2, hid)
        else
          Lean.throwError "Unexpected same-packet output at {name}: {ty}"
      goal := nextGoal
      cursor := nextCursor
    Lean.Elab.Tactic.replaceMainGoal [goal]
  -- END SAME_PACKET_CANDIDATE P03L224
  have compactPacketP03L228 :=
    OriginalASDRegularSourcePRO002HigherOrdinaryNativeWeakReads.the_same_actual_ordinary_body_chart_reads_every_native_order_and_tensor_rank
      S hGeom hWeight hWeightPos a₀ L Uhat O hUhat hO hCompact hClosure hChartSub hρ hρpos hMeasured
        2 k (Xhi 2) (hhi 2)
  -- BEGIN SAME_PACKET_CANDIDATE P03L228
  run_tac do
    let names : Array Lean.Name := #[`D2k, `ch2k, `r2k, `hD2k, `hch2k, `hz2k, `hb2k, `hc2k, `hw2k, `hp2k]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `compactPacketP03L228).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"compact_tail_P03L228_{i}"
        let h := Lean.mkFVar cursor
        let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
        if i + 1 == names.size then
          let (hid, g1) ← goal.note name h (some ty)
          pure (g1, hid)
        else if ty.isAppOfArity ``_root_.Exists 2 then
          let a := ty.getAppArgs[0]!
          let pred := ty.getAppArgs[1]!
          let u ← Lean.Meta.getLevel a
          let val := Lean.mkAppN (Lean.mkConst ``Classical.choose [u]) #[a, pred, h]
          let (xid, g1) ← (← goal.define name a val).intro1P
          g1.withContext do
            let tail := (Lean.mkApp pred (Lean.mkFVar xid)).headBeta
            let spec := Lean.mkAppN (Lean.mkConst ``Classical.choose_spec [u]) #[a, pred, h]
            let (hid, g2) ← g1.note tailName spec (some tail)
            pure (g2, hid)
        else if ty.isAppOfArity ``And 2 then
          let a := ty.getAppArgs[0]!
          let c := ty.getAppArgs[1]!
          let left := Lean.mkAppN (Lean.mkConst ``And.left) #[a, c, h]
          let right := Lean.mkAppN (Lean.mkConst ``And.right) #[a, c, h]
          let (_, g1) ← goal.note name left (some a)
          let (hid, g2) ← g1.note tailName right (some c)
          pure (g2, hid)
        else
          Lean.throwError "Unexpected same-packet output at {name}: {ty}"
      goal := nextGoal
      cursor := nextCursor
    Lean.Elab.Tactic.replaceMainGoal [goal]
  -- END SAME_PACKET_CANDIDATE P03L228
  let tau0 := scalarReadTwelve hcolor
  let tau2 := twoReadTwelve hcolor
  let Rcanon : TY →L[ℝ] Lp Twelve 2 flat :=
    (tau0.compLpL 2 flat).comp ((r00 []).comp Y0) +
      (tau2.compLpL 2 flat).comp ((r20 []).comp Y2)
  have hRcanonCore (b0 : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 0)
      (b2 : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 2 0) (y : TY)
      (hy : y.val = WithLp.toLp 2
        (ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 0 b0,
         ASDDomains.jetMap E J S.atlas g μ Aref Dref 2 0 b2)) :
      (fun z => Rcanon y z) =ᵐ[flat] fun z =>
        tau0 (lit 0 b0.val.val z) + tau2 (lit 2 b2.val.val z) := by
    have hy0 : (Y0 y).val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 0 b0 := by
      change (WithLp.ofLp y.val).1 = _
      rw [hy]
    have hy2 : (Y2 y).val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 2 0 b2 := by
      change (WithLp.ofLp y.val).2 = _
      rw [hy]
    have hr0 := (hc00 b0 (Y0 y) hy0).2 [] (by simp)
    have hr2 := (hc20 b2 (Y2 y) hy2).2 [] (by simp)
    filter_upwards [Lp.coeFn_add (tau0.compLpL 2 flat (r00 [] (Y0 y)))
      (tau2.compLpL 2 flat (r20 [] (Y2 y))),
      tau0.coeFn_compLpL (r00 [] (Y0 y)),tau2.coeFn_compLpL (r20 [] (Y2 y)),hr0,hr2]
      with z hadd h0 h2 hr0 hr2
    change (tau0.compLpL 2 flat (r00 [] (Y0 y)) + tau2.compLpL 2 flat (r20 [] (Y2 y))) z = _
    change (tau0.compLpL 2 flat (r00 [] (Y0 y))) z = tau0 (r00 [] (Y0 y) z) at h0
    change (tau2.compLpL 2 flat (r20 [] (Y2 y))) z = tau2 (r20 [] (Y2 y) z) at h2
    change (tau0.compLpL 2 flat (r00 [] (Y0 y)) + tau2.compLpL 2 flat (r20 [] (Y2 y))) z = _ at hadd
    rw [hadd]
    change (tau0.compLpL 2 flat (r00 [] (Y0 y))) z +
      (tau2.compLpL 2 flat (r20 [] (Y2 y))) z = _
    rw [h0,h2,hr0,hr2]
    rfl
  have hR : Rlow = Rcanon := by
    have h := same_literal_Lp_target_reads_commute_with_the_given_original_target_restriction
      S 1 1 le_rfl TY TY hTY (ContinuousLinearMap.id ℝ TY)
      (fun y => by rfl) flat Rlow Rcanon
      (fun T0 T2 z => tau0 (lit 0 T0 z) + tau2 (lit 2 T2 z)) hRlow hRcanonCore
    apply ContinuousLinearMap.ext
    intro z
    have hz := congrArg (fun M : TY →L[ℝ] Lp Twelve 2 flat => M z) h
    change Rlow z = Rcanon z at hz
    exact hz
  have hcoh0 : (r00 []).comp (down 0) = r0k [] :=
    same_literal_Lp_tensor_reads_commute_with_the_given_original_jet_restriction
      S 0 0 k (Nat.zero_le k) (Xlo 0) (Xhi 0) (hhi 0) (down 0) (hdown 0)
      flat (r00 []) (r0k []) (lit 0)
      (fun b x hx => (hc00 b x hx).2 [] (by simp))
      (fun b x hx => (hc0k b x hx).2 [] (by simp))
  have hcoh2 : (r20 []).comp (down 2) = r2k [] :=
    same_literal_Lp_tensor_reads_commute_with_the_given_original_jet_restriction
      S 2 0 k (Nat.zero_le k) (Xlo 2) (Xhi 2) (hhi 2) (down 2) (hdown 2)
      flat (r20 []) (r2k []) (lit 2)
      (fun b x hx => (hc20 b x hx).2 [] (by simp))
      (fun b x hx => (hc2k b x hx).2 [] (by simp))
  let x0 : Xhi 0 := ⟨f0.val,by
    change f0.val ∈ (originalNativeSobolevSubmodule S 0 k : Set _)
    exact Eq.mpr (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 0 k) =>
      f0.val ∈ A) (hhi 0)) f0.property⟩
  let x2 : Xhi 2 := ⟨f2.val,by
    change f2.val ∈ (originalNativeSobolevSubmodule S 2 k : Set _)
    exact Eq.mpr (congrArg (fun A : Set (ASDDomains.JetSpace S.measure 2 k) =>
      f2.val ∈ A) (hhi 2)) f2.property⟩
  have hOU : O ⊆ Uhat := subset_closure.trans hClosure
  have hAEFlat : ∀ᵐ z ∂flat,z ∈ O := ae_restrict_mem hO.measurableSet
  have hPhysAC : phys ≪ flat := withDensity_absolutelyContinuous _ _
  have hAEPhys : ∀ᵐ z ∂phys,z ∈ O := hPhysAC.ae_le hAEFlat
  let rhoLocal := O.piecewise ρ (fun _ => 0)
  have hRhoLocal : Measurable rhoLocal :=
    measurable_chart_piecewise hO (hρ.continuousOn.mono hOU) 0
  have hRhoEq : (fun z => ENNReal.ofReal (rhoLocal z)) =ᵐ[flat]
      fun z => ENNReal.ofReal (ρ z) := hAEFlat.mono fun z hz =>
    congrArg ENNReal.ofReal (Set.piecewise_eq_of_mem _ _ _ hz)
  have hRhoAE : AEMeasurable (fun z => ENNReal.ofReal (ρ z)) flat :=
    (hRhoLocal.ennreal_ofReal.aemeasurable).congr hRhoEq
  have hFlatAC : flat ≪ phys := withDensity_absolutelyContinuous' hRhoAE
    (hAEFlat.mono fun z hz => (ENNReal.ofReal_pos.mpr (hρpos z (hOU hz))).ne')
  have hCoord : ContDiff ℝ ∞ coord := contDiff_const.add L.contDiff
  have hTarget (z : V) (hz : z ∈ Uhat) : coord z ∈ c.target := (hChartSub hz).1
  have hqCont : ContinuousOn qMap Uhat :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a₀).comp hCoord.continuous.continuousOn hTarget
  let qLocal := O.piecewise qMap (fun _ => a₀)
  have hqLocal : Measurable qLocal := measurable_chart_piecewise hO (hqCont.mono hOU) a₀
  have hqEq : qLocal =ᵐ[phys] qMap := hAEPhys.mono fun z hz =>
    Set.piecewise_eq_of_mem _ _ _ hz
  have hqMP : MeasurePreserving qLocal phys (μ.restrict ΩO) :=
    ⟨hqLocal,(Measure.map_congr hqEq).trans hMeasured⟩
  have hqQMP : Measure.QuasiMeasurePreserving qLocal phys (μ.restrict ΩO) :=
    ⟨hqLocal,hqMP.map_eq ▸ Measure.absolutelyContinuous_of_le le_rfl⟩
  have hNative0 : (fun q => (Y0 y).val 0 q) =ᵐ[μ.restrict ΩO]
      fun q => (down 0 x0).val 0 q := by
    filter_upwards [hy] with q hq
    change (WithLp.ofLp y.val).1 0 q = f0.val 0 q
    exact congrArg (fun v => (WithLp.ofLp v).1) hq
  have hNative2 : (fun q => (Y2 y).val 0 q) =ᵐ[μ.restrict ΩO]
      fun q => (down 2 x2).val 0 q := by
    filter_upwards [hy] with q hq
    change (WithLp.ofLp y.val).2 0 q = f2.val 0 q
    exact congrArg (fun v => (WithLp.ofLp v).2) hq
  have hy0 : r00 [] (Y0 y) = r00 [] (down 0 x0) := by
    apply Lp.ext
    apply hFlatAC.ae_le
    filter_upwards [hz00 (Y0 y),hz00 (down 0 x0),hqQMP.ae hNative0,hqEq]
      with z hz1 hz2 hn hq
    change (Y0 y).val 0 (qLocal z) = (down 0 x0).val 0 (qLocal z) at hn
    rw [hq] at hn
    exact hz1.trans ((congrArg (ch00 z) hn).trans hz2.symm)
  have hy2 : r20 [] (Y2 y) = r20 [] (down 2 x2) := by
    apply Lp.ext
    apply hFlatAC.ae_le
    filter_upwards [hz20 (Y2 y),hz20 (down 2 x2),hqQMP.ae hNative2,hqEq]
      with z hz1 hz2 hn hq
    change (Y2 y).val 0 (qLocal z) = (down 2 x2).val 0 (qLocal z) at hn
    rw [hq] at hn
    exact hz1.trans ((congrArg (ch20 z) hn).trans hz2.symm)
  let jets0 := fun word => tau0.compLpL 2 flat (r0k word x0)
  let jets2 := fun word => tau2.compLpL 2 flat (r2k word x2)
  have hw0 : OrderedWeakJets O k jets0 :=
    same_fixed_linear_read_preserves_every_actual_ordered_weak_jet tau0 O k
      (fun word => r0k word x0) (hw0k x0)
  have hw2 : OrderedWeakJets O k jets2 :=
    same_fixed_linear_read_preserves_every_actual_ordered_weak_jet tau2 O k
      (fun word => r2k word x2) (hw2k x2)
  refine ⟨fun word => jets0 word + jets2 word,weak_add hCompact k hw0 hw2,?_⟩
  rw [hR]
  change tau0.compLpL 2 flat (r0k [] x0) + tau2.compLpL 2 flat (r2k [] x2) =
    tau0.compLpL 2 flat (r00 [] (Y0 y)) + tau2.compLpL 2 flat (r20 [] (Y2 y))
  rw [hy0,hy2]
  have hc0 := congrArg (fun M => M x0) hcoh0
  have hc2 := congrArg (fun M => M x2) hcoh2
  change r00 [] (down 0 x0) = r0k [] x0 at hc0
  change r20 [] (down 2 x2) = r2k [] x2 at hc2
  rw [hc0,hc2]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryLocalTargetWeakForcing

#print axioms KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryLocalTargetWeakForcing.same_original_higher_target_components_have_the_same_local_physical_forcing
end
end OrdinaryLocalProofUnit2
end CompactLocalReferenceProofUnit2

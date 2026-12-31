import KnotHolonomy.ProofExecution20261113.S4FiniteCenterHeatCutoffs
import KnotHolonomy.ProofExecution20261113.S4FinitePhysicalHeatPatchAssembly
import KnotHolonomy.ProofExecution20261113.S4ActualLiftOfTheSameNativeHeatCutoff
import KnotHolonomy.ProofExecution20261113.S4ActualPointCenteredDiracChartAtlas
import KnotHolonomy.ProofExecution20261113.S4SamePhysicalNormalCapReadback

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped Interval Pointwise BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option linter.unusedTactic false
set_option linter.style.haveILetI false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4NativeRadialHeatFamilyWithPhysicalJets

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B693:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_961fc8115521_B693_BOUNDARIES.log" .append (fun out => out.putStrLn message)
  else if (cwd.parent.bind fun path => path.fileName) == some "B693" then
    IO.FS.withFile "B693_RESIDENT_BOUNDARIES.log" .append (fun out => out.putStrLn message)

run_cmd recordBoundary "BEGIN"

private abbrev Sphere := S4StereographicMetric.S4
private abbrev Coord := E4 × E4
private abbrev ChartIndex := Fin 2 × Fin 2
private abbrev ChartFiber := EuclideanSpace ℂ ChartIndex
private abbrev ChartPair := WithLp 2 (ChartFiber × ChartFiber)
private abbrev ChartMap := ChartFiber →L[ℂ] ChartFiber
private abbrev Ambient (n : ℕ) := EuclideanSpace ℂ (Fin (n+n))
private abbrev KernelMap (n : ℕ) := Ambient n →L[ℂ] Ambient n
private abbrev TimeKernel (n : ℕ) := ℝ → Sphere × Sphere → KernelMap n
private abbrev NormalFiber := EuclideanSpace ℂ (Fin 8)
private abbrev NormalMap := NormalFiber →L[ℂ] NormalFiber

private def chartRead (c : Bool) (q : Sphere) : E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH q else RoundS4CyclicGeometry.chartZeroOPH q

private def physicalAngle (q : Sphere × Sphere) : ℝ :=
  InnerProductGeometry.angle (q.2 : E5) (q.1 : E5)

private def physicalGaussian (t : ℝ) (q : Sphere × Sphere) : ℝ :=
  ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(physicalAngle q ^ 2) / (4 * t))

private def chartPairToSphere (c : Bool) (w : Coord) : Sphere × Sphere :=
  (sphereMap c w.1, sphereMap c w.2)

private def coordinatePhase (c : Bool) (w : Coord) : ℝ :=
  physicalAngle (chartPairToSphere c w) ^ 2 / 4

private def liftPhysical {n : ℕ} (c : Bool) (f : Coord → KernelMap n)
    (q : Sphere × Sphere) : KernelMap n := by
  classical
  exact if q.1 ∈ Set.range (sphereMap c) ∧ q.2 ∈ Set.range (sphereMap c) then
    f (chartRead c q.1, chartRead c q.2) else 0

private def chartDirac {n : ℕ} (Ac : Bool → Fin 4 → E4 → ChartMap)
    (Bc : Bool → E4 → ChartMap) (G : E4 → ChartPair →L[ℂ] Ambient n)
    (H : E4 → Ambient n →L[ℂ] ChartPair) (f : E4 → Ambient n) (x : E4) : Ambient n :=
  let act := fun (s : Bool) (g : E4 → ChartFiber) (y : E4) =>
    (∑ i : Fin 4, Ac s i y (fderiv ℝ g y (S4StereographicMetric.basis i))) + Bc s y (g y)
  let Dloc := fun (g : E4 → ChartPair) (y : E4) =>
    (WithLp.toLp 2
      (act true (fun z => (WithLp.ofLp (g z)).2) y,
       act false (fun z => (WithLp.ofLp (g z)).1) y) : ChartPair)
  G x (Dloc (fun y => H y (f y)) x)

private def liftedNormalCoefficient {n : ℕ}
    (G : E4 → ChartPair →L[ℂ] Ambient n) (H : E4 → Ambient n →L[ℂ] ChartPair)
    (Linv : Coord → Coord) (U : ℕ → Coord → NormalMap) (j : ℕ) (w : Coord) : KernelMap n :=
  let idx : ChartIndex ⊕ ChartIndex ≃ Fin 8 := (Fintype.equivFin (ChartIndex ⊕ ChartIndex)).trans
    (Equiv.cast (congrArg Fin (by decide : Fintype.card (ChartIndex ⊕ ChartIndex) = 8)))
  let Xi : ChartPair ≃ₗᵢ[ℂ] NormalFiber :=
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : ChartIndex ⊕ ChartIndex => ℂ)).symm.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ idx)
  let Xiₗ := Xi.toContinuousLinearEquiv.toContinuousLinearMap
  let Xiᵢ := Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap
  (G w.1).comp (Xiᵢ.comp ((U j (Linv w)).comp (Xiₗ.comp (H w.2))))

private def physicalFinish {n : ℕ} (Dnat : (Sphere → Ambient n) → Sphere → Ambient n)
    (P : Sphere → KernelMap n) (c : Bool) (y₀ : E4) (R : ℝ)
    (Dp : (E4 → Ambient n) → E4 → Ambient n) (Q : ℕ → Coord → KernelMap n)
    (K : Set Coord) (a : ℝ) (χ : Coord → ℝ) : Prop :=
  let Z := Coord
  let Famb := Ambient n
  let M := KernelMap n
  let p := sphereMap c
  let Y := Metric.ball y₀ R
  let I := (𝓡 4).prod (𝓡 4)
  let toSphere := chartPairToSphere c
  let d := physicalAngle
  let gphys := physicalGaussian
  let φ := coordinatePhase c
  let gauss := fun (t : ℝ) (w : Z) => ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(φ w) / t)
  let Kglob := toSphere '' K
  let lift := liftPhysical (n := n) c
  let coeff (j : ℕ) : Sphere × Sphere → M := lift (fun w => χ w • Q j w)
  IsCompact Kglob ∧
  (∀ j v, ContMDiff I 𝓘(ℝ, Famb) ∞ (fun q : Sphere × Sphere => coeff j q v)) ∧
  (∀ (j : ℕ) (w : Z), coeff j (toSphere w) = χ w • Q j w) ∧
  (∀ (j : ℕ) (q : Sphere × Sphere), q ∉ Kglob → coeff j q = 0) ∧
  (∀ y ∈ Y, χ (y,y) = 1 → coeff 0 (p y,p y) = P (p y)) ∧
  ∀ k : ℕ,
  let poly := fun (t : ℝ) (q : Sphere × Sphere) =>
    ∑ j ∈ Finset.range (k+1), (t ^ j) • coeff j q
  let L := fun (t : ℝ) (q : Sphere × Sphere) => gphys t q • poly t q
  let LD := fun (t : ℝ) (q : Sphere × Sphere) => gphys t q •
    (((-2) / t + d q ^ 2 / (4 * t ^ 2)) • poly t q +
      ∑ j ∈ Finset.range (k+1), ((j : ℝ) * t ^ (j-1)) • coeff j q)
  ∃ Rloc : ℝ → Z → M,
  let Rglob := fun t : ℝ => lift (Rloc t)
  (∀ (t : ℝ), 0 < t → ∀ (w : Z) (v : Famb),
    let loc := fun (s : ℝ) (w' : Z) =>
      χ w' • (gauss s w' • (∑ j ∈ Finset.range (k+1), (s ^ j) • Q j w'))
    L t (toSphere w) = loc t w ∧
    Rglob t (toSphere w) = Rloc t w ∧
    LD t (toSphere w) v + Dp (Dp (fun x : E4 => loc t (x,w.2) v)) w.1 = Rloc t w v) ∧
  (∀ (t : ℝ), 0 < t → ∀ v : Famb,
    ContMDiff I 𝓘(ℝ, Famb) ∞ (fun q : Sphere × Sphere => L t q v) ∧
    ∀ y : Sphere, ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ (fun x : Sphere => L t (x,y) v)) ∧
  (∀ (J : ℝ → Sphere × Sphere → M), J = L ∨ J = LD ∨ J = Rglob →
    ContinuousOn (fun z : ℝ × (Sphere × Sphere) => J z.1 z.2)
      {z : ℝ × (Sphere × Sphere) | 0 < z.1}) ∧
  (∀ (t : ℝ), 0 < t → ∀ (q : Sphere × Sphere) (v : Famb),
    P q.1 (L t q v) = L t q v ∧ L t q (P q.2 v) = L t q v ∧
    (q ∉ Kglob ∨ a < d q → L t q = 0 ∧ LD t q = 0 ∧ Rglob t q = 0) ∧
    HasDerivAt (fun s : ℝ => L s q v) (LD t q v) t ∧
    LD t q v + Dnat (Dnat (fun x : Sphere => L t (x,q.2) v)) q.1 = Rglob t q v) ∧
  ∃ B₀ : ℝ, 0 ≤ B₀ ∧
    ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ (q : Sphere × Sphere) (v : Famb),
      ‖L t q v‖ ≤ B₀ * gphys t q * ‖v‖ ∧
      ‖L t q v - gphys t q • coeff 0 q v‖ ≤ B₀ * t * gphys t q * ‖v‖ ∧
      ‖Rglob t q v‖ ≤ B₀ * (gphys t q * t ^ k +
        (t ^ 3)⁻¹ * Real.exp (-(a ^ 2 / 16) / t)) * ‖v‖

private def heatPolynomial {n : ℕ} (N : ℕ) (U : ℕ → Sphere × Sphere → KernelMap n)
    (t : ℝ) (w : Sphere × Sphere) : KernelMap n :=
  ∑ j ∈ Finset.range (N + 1), t ^ j • U j w

private def patchHeat {n : ℕ} (N : ℕ) (U : ℕ → Sphere × Sphere → KernelMap n) :
    TimeKernel n := fun t w => physicalGaussian t w • heatPolynomial N U t w

private def patchHeatDerivative {n : ℕ} (N : ℕ) (U : ℕ → Sphere × Sphere → KernelMap n) :
    TimeKernel n := fun t w =>
  physicalGaussian t w • (((-2) / t + physicalAngle w ^ 2 / (4 * t^2)) • heatPolynomial N U t w +
    ∑ j ∈ Finset.range (N + 1), ((j : ℝ) * t ^ (j-1)) • U j w)

private def jointPositive {n : ℕ} (K : TimeKernel n) : Prop :=
  ContinuousOn (fun z : ℝ × (Sphere × Sphere) => K z.1 z.2)
    {z : ℝ × (Sphere × Sphere) | 0 < z.1}

private structure LocalPatchProperties {n : ℕ}
    (Dnat : (Sphere → Ambient n) → Sphere → Ambient n) (P : Sphere → KernelMap n)
    (ρ : Sphere → ℝ) (a : ℝ) (N : ℕ) (U : ℕ → Sphere × Sphere → KernelMap n)
    (R : TimeKernel n) (C : ℝ) : Prop where
  nonnegative : 0 ≤ C
  coefficientSmooth :
    ∀ j v, ContMDiff ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, Ambient n) ∞ (fun w : Sphere × Sphere => U j w v)
  diagonal : ∀ y : Sphere, ρ y ≠ 0 → U 0 (y,y) = P y
  joint : jointPositive (patchHeat N U) ∧ jointPositive (patchHeatDerivative N U) ∧ jointPositive R
  outside : ∀ (t : ℝ) (w : Sphere × Sphere), 0 < t → a < physicalAngle w →
    patchHeat N U t w = 0 ∧ patchHeatDerivative N U t w = 0 ∧ R t w = 0
  heatSmooth : ∀ (t : ℝ), 0 < t → ∀ v : Ambient n,
    ContMDiff ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, Ambient n) ∞
      (fun w : Sphere × Sphere => patchHeat N U t w v) ∧
    ∀ y : Sphere, ContMDiff (𝓡 4) 𝓘(ℝ, Ambient n) ∞ (fun x : Sphere => patchHeat N U t (x,y) v)
  project : ∀ (t : ℝ), 0 < t → ∀ (w : Sphere × Sphere) (v : Ambient n),
    P w.1 (patchHeat N U t w v) = patchHeat N U t w v ∧
    patchHeat N U t w (P w.2 v) = patchHeat N U t w v
  residual : ∀ (t : ℝ), 0 < t → ∀ (w : Sphere × Sphere) (v : Ambient n),
    HasDerivAt (fun s : ℝ => patchHeat N U s w v) (patchHeatDerivative N U t w v) t ∧
    patchHeatDerivative N U t w v + Dnat (Dnat (fun x : Sphere => patchHeat N U t (x,w.2) v)) w.1 =
      R t w v
  bounded : ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ (w : Sphere × Sphere) (v : Ambient n),
    ‖patchHeat N U t w v‖ ≤ C * physicalGaussian t w * ‖v‖ ∧
    ‖patchHeat N U t w v - physicalGaussian t w • U 0 w v‖ ≤ C * t * physicalGaussian t w * ‖v‖ ∧
    ‖R t w v‖ ≤ C * (physicalGaussian t w * t ^ N +
      (t ^ 3)⁻¹ * Real.exp (-(a ^ 2 / 16) / t)) * ‖v‖

private theorem finishedPatchValues {n : ℕ}
    (Dnat : (Sphere → Ambient n) → Sphere → Ambient n) (P : Sphere → KernelMap n)
    (c : Bool) (y₀ : E4) (R₀ : ℝ) (Dp : (E4 → Ambient n) → E4 → Ambient n)
    (Q : ℕ → Coord → KernelMap n) (K : Set Coord) (a : ℝ) (χ : Coord → ℝ) (N : ℕ)
    (ρ : Sphere → ℝ) (hFinish : physicalFinish Dnat P c y₀ R₀ Dp Q K a χ)
    (hDiag : ∀ y : Sphere, ρ y ≠ 0 →
      ∃ b ∈ Metric.ball y₀ R₀, sphereMap c b = y ∧ χ (b,b) = 1) :
    ∃ (R : TimeKernel n) (C : ℝ),
      LocalPatchProperties Dnat P ρ a N (fun j => liftPhysical c (fun w => χ w • Q j w)) R C := by
  let U (j : ℕ) := liftPhysical c (fun w => χ w • Q j w)
  obtain ⟨_, hSmoothCoefficients, _, _, hSeed, hOrders⟩ := hFinish
  obtain ⟨Rcoord, _, hSmoothHeat, hJoint, hEquation, C, hC, hBound⟩ := hOrders N
  let R : TimeKernel n := fun t => liftPhysical c (Rcoord t)
  have hSeedAtSupport (y : Sphere) (hy : ρ y ≠ 0) : U 0 (y,y) = P y := by
    obtain ⟨b, hb, rfl, hχ⟩ := hDiag y hy
    exact hSeed b hb hχ
  have hJointHeat : jointPositive (patchHeat N U) := hJoint _ (Or.inl rfl)
  have hJointDerivative : jointPositive (patchHeatDerivative N U) := hJoint _ (Or.inr (Or.inl rfl))
  have hJointResidual : jointPositive R := hJoint _ (Or.inr (Or.inr rfl))
  refine ⟨R, C, hC, hSmoothCoefficients, hSeedAtSupport,
    ⟨hJointHeat, hJointDerivative, hJointResidual⟩, ?_, hSmoothHeat, ?_, ?_, hBound⟩
  · intro t w ht hw
    exact (hEquation t ht w 0).2.2.1 (Or.inr hw)
  · intro t ht w v
    have hv := hEquation t ht w v
    exact ⟨hv.1, hv.2.1⟩
  · intro t ht w v
    exact (hEquation t ht w v).2.2.2

private theorem physicalAngle_diagonal (q : Sphere) : physicalAngle (q,q) = 0 := by
  have hq : ‖(q : E5)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using q.2
  have hne : (q : E5) ≠ 0 := by
    intro h
    simp [h] at hq
  exact InnerProductGeometry.angle_self hne

run_cmd recordBoundary "EXACT_ARBITRARY_CUTOFF_AND_LITERAL_PATCH_OUTPUTS"

private def exactNativeHeatFamilyWithPhysicalJets : Prop :=
    let S4 := S4StereographicMetric.S4
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
      (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
    (∀ (f : S4 → ℂ) (s : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun x => f x • s x) q v =
          f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q) →
    (∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
          inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
    let VP := TwistedPlus E;
    let VM := TwistedMinus E;
    ∀ n : ℕ,
      let Camb := EuclideanSpace ℂ (Fin n);
      let Famb := EuclideanSpace ℂ (Fin (n+n));
      ∀ (IP : (p : S4) → VP p →ₗᵢ[ℂ] Camb) (IM : (p : S4) → VM p →ₗᵢ[ℂ] Camb)
        (JP : (p : S4) → Camb →ₗ[ℂ] VP p) (JM : (p : S4) → Camb →ₗ[ℂ] VM p)
        (XiAmb : WithLp 2 (Camb × Camb) ≃ₗᵢ[ℂ] Famb) (P : S4 → Famb →L[ℂ] Famb),
        (∀ p z, JP p (IP p z) = z) → (∀ p z, JM p (IM p z) = z) →
        (∀ p (y z : Camb), P p (XiAmb (WithLp.toLp 2 (y,z))) =
          XiAmb (WithLp.toLp 2 (IP p (JP p y),IM p (JM p z)))) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Camb) ∞
          (fun q : Bundle.TotalSpace TensorModel VP => IP q.proj q.snd) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Camb) ∞
          (fun q : Bundle.TotalSpace TensorModel VM => IM q.proj q.snd) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, Camb)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun y : S4 × Camb => Bundle.TotalSpace.mk' TensorModel y.1 (JP y.1 y.2)) →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, Camb)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun y : S4 × Camb => Bundle.TotalSpace.mk' TensorModel y.1 (JM y.1 y.2)) →
      let readP := fun (f : S4 → Famb) (q : S4) => JP q (WithLp.ofLp (XiAmb.symm (f q))).1
      let readM := fun (f : S4 → Famb) (q : S4) => JM q (WithLp.ofLp (XiAmb.symm (f q))).2
      let Dnat := fun (f : S4 → Famb) (q : S4) =>
        XiAmb (WithLp.toLp 2
          (IP q (S4TwistedDirac.diracMinus E A (readM f) q),
           IM q (S4TwistedDirac.diracPlus E A (readP f) q)))
      let I := (𝓡 4).prod (𝓡 4)
      let M := Famb →L[ℂ] Famb
      let d := fun (w : S4 × S4) => InnerProductGeometry.angle (w.2 : E5) (w.1 : E5)
      let gauss := fun (s : ℝ) (w : S4 × S4) =>
        ((4 * Real.pi * s) ^ 2)⁻¹ * Real.exp (-(d w ^ 2) / (4 * s))
      let Ker := ℝ → S4 × S4 → M
      let joint := fun (Q : Ker) =>
        ContinuousOn (fun z : ℝ × (S4 × S4) => Q z.1 z.2)
          {z : ℝ × (S4 × S4) | 0 < z.1}
      ∀ (m : ℕ), 0 < m →
        ∃ (k : ℕ) (a : ℝ) (ρ : Fin k → S4 → ℝ)
          (Uloc : Fin k → ℕ → S4 × S4 → M) (R : Fin k → Ker) (C₀ C₁ : ℝ),
          0 < a ∧ a < Real.pi / 2 ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
          (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ρ i)) ∧
          (∀ i y, 0 ≤ ρ i y ∧ ρ i y ≤ 1) ∧ (∀ y : S4, ∑ i : Fin k, ρ i y = 1) ∧
          (∀ i j v, ContMDiff I 𝓘(ℝ, Famb) ∞ (fun w : S4 × S4 => Uloc i j w v)) ∧
          (∀ (i : Fin k) (y : S4), ρ i y ≠ 0 → Uloc i 0 (y,y) = P y) ∧
          (∀ i : Fin k,
            ∃ (q : S4) (c : Bool) (y₀ : E4) (r R : ℝ),
              0 < r ∧ r < Real.pi / 2 ∧ 0 < R ∧
              let Uplus := S4LocalTwistedCharts.plusBase E q q
              let Uminus := S4LocalTwistedCharts.minusBase E q q
              let p := sphereMap c
              let O := p ⁻¹' (Uplus ∩ Uminus)
              p y₀ = q ∧ y₀ ∈ O ∧ IsOpen O ∧
              let B := Fin 2 × Fin 2
              let C := EuclideanSpace ℂ B
              let CM := C →L[ℂ] C
              let Pair := WithLp 2 (C × C)
              let Yvec := fun (i : Fin 4) (x : E4) => nativeTangent c x (S4StereographicMetric.basis i)
              let gInv := fun x : E4 => (conformalFactor x ^ 2)⁻¹
              let cp := fun (j : B) (y : S4) =>
                ((S4LocalTwistedCharts.plusChart q).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
                  (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E q j.2 y)
              let cm := fun (j : B) (y : S4) =>
                ((S4LocalTwistedCharts.minusChart q).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
                  (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E q j.2 y)
              let coordP := fun (q : S4) (z : TwistedPlus E q) =>
                (WithLp.toLp 2 (fun j : B => inner ℂ (cp j q) z) : C)
              let coordM := fun (q : S4) (z : TwistedMinus E q) =>
                (WithLp.toLp 2 (fun j : B => inner ℂ (cm j q) z) : C)
              let DP := S4TwistedCovariantDerivative.tensorConnectionPlus E A
              let DM := S4TwistedCovariantDerivative.tensorConnectionMinus E A
              let γP := fun (i : Fin 4) (j : B) (x : E4) =>
                coordP (p x) (DP (cp j) (p x) (Yvec i x))
              let γM := fun (i : Fin 4) (j : B) (x : E4) =>
                coordM (p x) (DM (cm j) (p x) (Yvec i x))
              let invP := fun (q : S4) (v : C) => ∑ j : B, v j • cp j q
              let invM := fun (q : S4) (v : C) => ∑ j : B, v j • cm j q
              ∃ (Ac : Bool → Fin 4 → E4 → CM) (Bc : Bool → E4 → CM),
                (∀ s i, ContDiffOn ℝ ∞ (Ac s i) O) ∧ (∀ s, ContDiffOn ℝ ∞ (Bc s) O) ∧
                (∀ (i : Fin 4) (x : E4) (v : C),
                  Ac false i x v = (∑ j : B, v j • coordM (p x)
                    (twistedCliffordPlus E (p x) (gInv x • Yvec i x) (cp j (p x)))) ∧
                  Ac true i x v = (∑ j : B, v j • coordP (p x)
                    (twistedCliffordMinus E (p x) (gInv x • Yvec i x) (cm j (p x))))) ∧
                (∀ (x : E4) (v : C),
                  Bc false x v = (∑ i : Fin 4, Ac false i x (∑ j : B, v j • γP i j x)) ∧
                  Bc true x v = (∑ i : Fin 4, Ac true i x (∑ j : B, v j • γM i j x))) ∧
                ∃ (G : E4 → Pair →L[ℂ] Famb) (H : E4 → Famb →L[ℂ] Pair),
                ContDiffOn ℝ ∞ G O ∧ ContDiffOn ℝ ∞ H O ∧
                (∀ x ∈ O, ∀ u : Pair, H x (G x u) = u) ∧
                (∀ x ∈ O, (G x).comp (H x) = P (p x)) ∧
                (∀ x ∈ O, ∀ z w : C, G x (WithLp.toLp 2 (z,w)) =
                  XiAmb (WithLp.toLp 2 (IP (p x) (invP (p x) z), IM (p x) (invM (p x) w)))) ∧
                (∀ x ∈ O, ∀ z w : Camb, H x (XiAmb (WithLp.toLp 2 (z,w))) =
                  WithLp.toLp 2 (coordP (p x) (JP (p x) z), coordM (p x) (JM (p x) w))) ∧
                let act := fun (s : Bool) (f : E4 → C) (x : E4) =>
                  (∑ i : Fin 4, Ac s i x (fderiv ℝ f x (S4StereographicMetric.basis i))) + Bc s x (f x)
                let Dloc := fun (f : E4 → Pair) (x : E4) =>
                  (WithLp.toLp 2
                    (act true (fun y => (WithLp.ofLp (f y)).2) x,
                     act false (fun y => (WithLp.ofLp (f y)).1) x) : Pair)
                let Dp := fun (f : E4 → Famb) (x : E4) => G x (Dloc (fun y => H y (f y)) x)
                let F₈ := EuclideanSpace ℂ (Fin 8)
                let M₈ := F₈ →L[ℂ] F₈
                let idx : B ⊕ B ≃ Fin 8 := (Fintype.equivFin (B ⊕ B)).trans
                  (Equiv.cast (congrArg Fin (by decide : Fintype.card (B ⊕ B) = 8)))
                let Xi : Pair ≃ₗᵢ[ℂ] F₈ :=
                  (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : B ⊕ B => ℂ)).symm.trans
                    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ idx)
                let Xiₗ := Xi.toContinuousLinearEquiv.toContinuousLinearMap
                let Xiᵢ := Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap
                let Z := E4 × E4
                let normRead := fun (y x : E4) => (conformalFactor y)⁻¹ • ambientDerivative c y x
                let normalValue := fun (z : Z) =>
                  Real.cos ‖z.1‖ • (p z.2 : E5) + Real.sinc ‖z.1‖ • normRead z.2 z.1
                let physicalRead := fun q : S4 => if c then RoundS4CyclicGeometry.chartInfinityOPH q
                  else RoundS4CyclicGeometry.chartZeroOPH q
                let J := fun x : E4 => Real.sinc ‖x‖ ^ 3
                let aVol := fun x : E4 => (Real.sqrt (J x))⁻¹
                let δ := fun x : E4 => (2 * J x)⁻¹ * fderiv ℝ J x x
                let φ := fun (w : Z) => (InnerProductGeometry.angle (p w.2 : E5) (p w.1 : E5)) ^ 2 / 4
                ∃ (N : Z → S4),
                  (∀ z : Z, (N z : E5) = normalValue z) ∧
                  let Ba := Metric.ball (0 : E4) r
                  let Y := Metric.ball y₀ R
                  let Ω := Ba ×ˢ Y
                  let F := fun z : Z => physicalRead (N z)
                  let S := fun z : Z => (F z, z.2)
                  let V := S '' Ω
                  IsOpen V ∧ V ⊆ O ×ˢ O ∧ ContDiffOn ℝ ∞ F Ω ∧
                  V = {w : Z | w.2 ∈ Y ∧ InnerProductGeometry.angle (p w.2 : E5) (p w.1 : E5) < r} ∧
                  (∀ z ∈ Ω, F z ∈ O ∧ z.2 ∈ O ∧ p (F z) = N z ∧ φ (S z) = ‖z.1‖ ^ 2 / 4) ∧
                  (∀ y ∈ Y, S (0, y) = (y, y)) ∧
                  ∃ (Linv : Z → Z) (Γ : Fin 4 → Z → M₈) (Pnorm : (Z → M₈) → Z → M₈)
                    (Rpar : Z → M₈) (U : ℕ → Z → M₈),
                    ContDiffOn ℝ ∞ Linv V ∧
                    (∀ z ∈ Ω, Linv (S z) = z) ∧
                    (∀ w ∈ V, Linv w ∈ Ω ∧ S (Linv w) = w ∧ (Linv w).2 = w.2) ∧
                    (∀ i, ContDiffOn ℝ ∞ (Γ i) Ω) ∧
                    (∀ i z, z ∈ Ω → (Γ i z).adjoint = -(Γ i z)) ∧
                    (∀ (i : Fin 4) z, z ∈ Ω → ∀ u : Pair,
                      let v := WithLp.ofLp u
                      let h := fderiv ℝ F z (S4StereographicMetric.basis i, (0 : E4))
                      Γ i z (Xi u) = Xi (WithLp.toLp 2
                        (∑ k : Fin 4, h k • (∑ j : B, v.1 j • γP k j (F z)),
                         ∑ k : Fin 4, h k • (∑ j : B, v.2 j • γM k j (F z))))) ∧
                    (∀ Q : Z → M₈, ContDiffOn ℝ ∞ Q Ω → ContDiffOn ℝ ∞ (Pnorm Q) Ω) ∧
                    ContDiffOn ℝ ∞ Rpar Ω ∧
                    (∀ z ∈ Ω, (Rpar z).adjoint * Rpar z = (1 : M₈) ∧
                      Rpar z * (Rpar z).adjoint = (1 : M₈) ∧
                      fderiv ℝ Rpar z (z.1, (0 : E4)) =
                        -((∑ i : Fin 4, z.1 i • Γ i z) * Rpar z)) ∧
                    (∀ y ∈ Y, Rpar (0, y) = (1 : M₈)) ∧
                    (∀ j, ContDiffOn ℝ ∞ (U j) Ω) ∧
                    (∀ z : Z, U 0 z = aVol z.1 • Rpar z) ∧
                    (∀ (j : ℕ) (z : Z),
                      U (j + 1) z = aVol z.1 • (Rpar z * (-∫ s in (0 : ℝ)..1, (s ^ j) •
                        ((Rpar (s • z.1, z.2)).adjoint *
                          (((aVol (s • z.1))⁻¹ : ℝ) • Pnorm (U j) (s • z.1, z.2)))))) ∧
                    let T := fun (Q : Z → M₈) (z : Z) =>
                      fderiv ℝ Q z (z.1, (0 : E4)) +
                        (∑ i : Fin 4, z.1 i • Γ i z) * Q z + δ z.1 • Q z
                    (∀ z ∈ Ω, T (U 0) z = 0) ∧
                    (∀ (j : ℕ) z, z ∈ Ω →
                      T (U (j + 1)) z + ((j + 1 : ℕ) : ℝ) • U (j + 1) z = -Pnorm (U j) z) ∧
                    let kernel := fun (Q : Z → M₈) (w : Z) =>
                      (G w.1).comp (Xiᵢ.comp ((Q (Linv w)).comp (Xiₗ.comp (H w.2))))
                    (∀ j, ContDiffOn ℝ ∞ (kernel (U j)) V ∧
                      ContDiffOn ℝ ∞ (kernel (Pnorm (U j))) V) ∧
                    (∀ y ∈ Y, kernel (U 0) (y, y) = P (p y)) ∧
                    (∀ (j : ℕ) (w : Z), w ∈ V → ∀ v : Famb,
                      P (p w.1) (kernel (U j) w v) = kernel (U j) w v ∧
                      kernel (U j) w (P (p w.2) v) = kernel (U j) w v) ∧
                    (∀ (Q : Z → M₈), ContDiffOn ℝ ∞ Q Ω → ∀ w ∈ V, ∀ v : Famb,
                      let column := fun x : E4 => kernel Q (x, w.2) v
                      Dp (Dp column) w.1 = kernel (Pnorm Q) w v) ∧
                    ∃ (χ : Z → ℝ),
                      ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ V ∧
                      (∀ w, 0 ≤ χ w ∧ χ w ≤ 1) ∧
                      (∀ y : S4, ρ i y ≠ 0 →
                        ∃ b ∈ Y, p b = y ∧ χ (b, b) = 1) ∧
                      (∀ j w, Uloc i j (p w.1, p w.2) = χ w • kernel (U j) w) ∧
                      (∀ (j : ℕ) (w : S4 × S4), w ∉ (Set.range p ×ˢ Set.range p) → Uloc i j w = 0)) ∧
          let poly := fun (i : Fin k) (t : ℝ) (w : S4 × S4) =>
            ∑ j ∈ Finset.range (m + 2 + 1), t ^ j • Uloc i j w
          let L := fun (i : Fin k) (t : ℝ) (w : S4 × S4) => gauss t w • poly i t w
          let LD := fun (i : Fin k) (t : ℝ) (w : S4 × S4) =>
            gauss t w • (((-2) / t + d w ^ 2 / (4 * t^2)) • poly i t w +
              ∑ j ∈ Finset.range (m + 2 + 1), ((j : ℝ) * t ^ (j-1)) • Uloc i j w)
          let K : Ker := fun t w => ∑ i : Fin k, ρ i w.2 • L i t w
          let KD : Ker := fun t w => ∑ i : Fin k, ρ i w.2 • LD i t w
          let Err : Ker := fun t w => ∑ i : Fin k, ρ i w.2 • R i t w
          let U : S4 × S4 → M := fun w => ∑ i : Fin k, ρ i w.2 • Uloc i 0 w
          (∀ i, joint (L i) ∧ joint (LD i) ∧ joint (R i)) ∧
          (∀ (i : Fin k) (t : ℝ) (w : S4 × S4), 0 < t → a < d w →
            L i t w = 0 ∧ LD i t w = 0 ∧ R i t w = 0) ∧
          (∀ v : Famb, ContMDiff I 𝓘(ℝ, Famb) ∞ (fun w : S4 × S4 => U w v)) ∧
          (∀ y : S4, U (y,y) = P y) ∧
          (∀ (t : ℝ), 0 < t → ∀ v : Famb,
            ContMDiff I 𝓘(ℝ, Famb) ∞ (fun w : S4 × S4 => K t w v) ∧
            ∀ y : S4, ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ (fun x : S4 => K t (x,y) v)) ∧
          (∀ (t : ℝ), 0 < t → ∀ (w : S4 × S4) (v : Famb),
            P w.1 (K t w v) = K t w v ∧ K t w (P w.2 v) = K t w v ∧
            (a < d w → K t w = 0 ∧ Err t w = 0) ∧
            HasDerivAt (fun s : ℝ => K s w v) (KD t w v) t ∧
            KD t w v + Dnat (Dnat (fun x : S4 => K t (x,w.2) v)) w.1 = Err t w v) ∧
          ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ (w : S4 × S4) (v : Famb),
            ‖K t w v‖ ≤ C₀ * gauss t w * ‖v‖ ∧
            ‖K t w v - gauss t w • U w v‖ ≤ C₀ * t * gauss t w * ‖v‖ ∧
            ‖Err t w v‖ ≤ C₁ * (((4 * Real.pi * t) ^ 2)⁻¹ * t ^ (m+2)) *
              Real.exp (-(d w ^ 2) / (32 * t)) * ‖v‖

theorem the_same_finite_heat_family_retains_its_actual_normal_frames_and_radial_coefficients :
    exactNativeHeatFamilyWithPhysicalJets.{u} := by
  unfold exactNativeHeatFamilyWithPhysicalJets
  intro S4 E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hLeibniz hMetric VP VM n Camb Famb IP IM JP JM XiAmb P
    hJP hJM hProjection hIP hIM hJPSmooth hJMSmooth readP readM Dnat I M d gauss Ker joint m hm
  obtain ⟨hCover, hAtlas⟩ :=
    S4ActualPointCenteredDiracChartAtlas.original_dirac_has_the_same_physical_coefficients_and_frames_at_every_centre
      E A hA hLeibniz hMetric n IP IM JP JM XiAmb P hJP hJM hProjection hIP hIM hJPSmooth hJMSmooth
  let localOutput (q : Sphere) (c : Bool) (y₀ : E4) (r R : ℝ)
      (weight : Sphere → ℝ) (coeff : ℕ → Sphere × Sphere → KernelMap n) : Prop :=
    0 < r ∧ r < Real.pi / 2 ∧ 0 < R ∧
    let Uplus := S4LocalTwistedCharts.plusBase E q q
    let Uminus := S4LocalTwistedCharts.minusBase E q q
    let p := sphereMap c
    let O := p ⁻¹' (Uplus ∩ Uminus)
    p y₀ = q ∧ y₀ ∈ O ∧ IsOpen O ∧
    let B := Fin 2 × Fin 2
    let C := EuclideanSpace ℂ B
    let CM := C →L[ℂ] C
    let Pair := WithLp 2 (C × C)
    let Yvec := fun (i : Fin 4) (x : E4) => nativeTangent c x (S4StereographicMetric.basis i)
    let gInv := fun x : E4 => (conformalFactor x ^ 2)⁻¹
    let cp := fun (j : B) (y : S4) =>
      ((S4LocalTwistedCharts.plusChart q).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E q j.2 y)
    let cm := fun (j : B) (y : S4) =>
      ((S4LocalTwistedCharts.minusChart q).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E q j.2 y)
    let coordP := fun (q : S4) (z : TwistedPlus E q) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cp j q) z) : C)
    let coordM := fun (q : S4) (z : TwistedMinus E q) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cm j q) z) : C)
    let DP := S4TwistedCovariantDerivative.tensorConnectionPlus E A
    let DM := S4TwistedCovariantDerivative.tensorConnectionMinus E A
    let γP := fun (i : Fin 4) (j : B) (x : E4) =>
      coordP (p x) (DP (cp j) (p x) (Yvec i x))
    let γM := fun (i : Fin 4) (j : B) (x : E4) =>
      coordM (p x) (DM (cm j) (p x) (Yvec i x))
    let invP := fun (q : S4) (v : C) => ∑ j : B, v j • cp j q
    let invM := fun (q : S4) (v : C) => ∑ j : B, v j • cm j q
    ∃ (Ac : Bool → Fin 4 → E4 → CM) (Bc : Bool → E4 → CM),
      (∀ s i, ContDiffOn ℝ ∞ (Ac s i) O) ∧ (∀ s, ContDiffOn ℝ ∞ (Bc s) O) ∧
      (∀ (i : Fin 4) (x : E4) (v : C),
        Ac false i x v = (∑ j : B, v j • coordM (p x)
          (twistedCliffordPlus E (p x) (gInv x • Yvec i x) (cp j (p x)))) ∧
        Ac true i x v = (∑ j : B, v j • coordP (p x)
          (twistedCliffordMinus E (p x) (gInv x • Yvec i x) (cm j (p x))))) ∧
      (∀ (x : E4) (v : C),
        Bc false x v = (∑ i : Fin 4, Ac false i x (∑ j : B, v j • γP i j x)) ∧
        Bc true x v = (∑ i : Fin 4, Ac true i x (∑ j : B, v j • γM i j x))) ∧
      ∃ (G : E4 → Pair →L[ℂ] Famb) (H : E4 → Famb →L[ℂ] Pair),
      ContDiffOn ℝ ∞ G O ∧ ContDiffOn ℝ ∞ H O ∧
      (∀ x ∈ O, ∀ u : Pair, H x (G x u) = u) ∧
      (∀ x ∈ O, (G x).comp (H x) = P (p x)) ∧
      (∀ x ∈ O, ∀ z w : C, G x (WithLp.toLp 2 (z,w)) =
        XiAmb (WithLp.toLp 2 (IP (p x) (invP (p x) z), IM (p x) (invM (p x) w)))) ∧
      (∀ x ∈ O, ∀ z w : Camb, H x (XiAmb (WithLp.toLp 2 (z,w))) =
        WithLp.toLp 2 (coordP (p x) (JP (p x) z), coordM (p x) (JM (p x) w))) ∧
      let act := fun (s : Bool) (f : E4 → C) (x : E4) =>
        (∑ i : Fin 4, Ac s i x (fderiv ℝ f x (S4StereographicMetric.basis i))) + Bc s x (f x)
      let Dloc := fun (f : E4 → Pair) (x : E4) =>
        (WithLp.toLp 2
          (act true (fun y => (WithLp.ofLp (f y)).2) x,
           act false (fun y => (WithLp.ofLp (f y)).1) x) : Pair)
      let Dp := fun (f : E4 → Famb) (x : E4) => G x (Dloc (fun y => H y (f y)) x)
      let F₈ := EuclideanSpace ℂ (Fin 8)
      let M₈ := F₈ →L[ℂ] F₈
      let idx : B ⊕ B ≃ Fin 8 := (Fintype.equivFin (B ⊕ B)).trans
        (Equiv.cast (congrArg Fin (by decide : Fintype.card (B ⊕ B) = 8)))
      let Xi : Pair ≃ₗᵢ[ℂ] F₈ :=
        (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : B ⊕ B => ℂ)).symm.trans
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ idx)
      let Xiₗ := Xi.toContinuousLinearEquiv.toContinuousLinearMap
      let Xiᵢ := Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap
      let Z := E4 × E4
      let normRead := fun (y x : E4) => (conformalFactor y)⁻¹ • ambientDerivative c y x
      let normalValue := fun (z : Z) =>
        Real.cos ‖z.1‖ • (p z.2 : E5) + Real.sinc ‖z.1‖ • normRead z.2 z.1
      let physicalRead := fun q : S4 => if c then RoundS4CyclicGeometry.chartInfinityOPH q
        else RoundS4CyclicGeometry.chartZeroOPH q
      let J := fun x : E4 => Real.sinc ‖x‖ ^ 3
      let aVol := fun x : E4 => (Real.sqrt (J x))⁻¹
      let δ := fun x : E4 => (2 * J x)⁻¹ * fderiv ℝ J x x
      let φ := fun (w : Z) => (InnerProductGeometry.angle (p w.2 : E5) (p w.1 : E5)) ^ 2 / 4
      ∃ (N : Z → S4),
        (∀ z : Z, (N z : E5) = normalValue z) ∧
        let Ba := Metric.ball (0 : E4) r
        let Y := Metric.ball y₀ R
        let Ω := Ba ×ˢ Y
        let F := fun z : Z => physicalRead (N z)
        let S := fun z : Z => (F z, z.2)
        let V := S '' Ω
        IsOpen V ∧ V ⊆ O ×ˢ O ∧ ContDiffOn ℝ ∞ F Ω ∧
        V = {w : Z | w.2 ∈ Y ∧ InnerProductGeometry.angle (p w.2 : E5) (p w.1 : E5) < r} ∧
        (∀ z ∈ Ω, F z ∈ O ∧ z.2 ∈ O ∧ p (F z) = N z ∧ φ (S z) = ‖z.1‖ ^ 2 / 4) ∧
        (∀ y ∈ Y, S (0, y) = (y, y)) ∧
        ∃ (Linv : Z → Z) (Γ : Fin 4 → Z → M₈) (Pnorm : (Z → M₈) → Z → M₈)
          (Rpar : Z → M₈) (U : ℕ → Z → M₈),
          ContDiffOn ℝ ∞ Linv V ∧
          (∀ z ∈ Ω, Linv (S z) = z) ∧
          (∀ w ∈ V, Linv w ∈ Ω ∧ S (Linv w) = w ∧ (Linv w).2 = w.2) ∧
          (∀ i, ContDiffOn ℝ ∞ (Γ i) Ω) ∧
          (∀ i z, z ∈ Ω → (Γ i z).adjoint = -(Γ i z)) ∧
          (∀ (i : Fin 4) z, z ∈ Ω → ∀ u : Pair,
            let v := WithLp.ofLp u
            let h := fderiv ℝ F z (S4StereographicMetric.basis i, (0 : E4))
            Γ i z (Xi u) = Xi (WithLp.toLp 2
              (∑ k : Fin 4, h k • (∑ j : B, v.1 j • γP k j (F z)),
               ∑ k : Fin 4, h k • (∑ j : B, v.2 j • γM k j (F z))))) ∧
          (∀ Q : Z → M₈, ContDiffOn ℝ ∞ Q Ω → ContDiffOn ℝ ∞ (Pnorm Q) Ω) ∧
          ContDiffOn ℝ ∞ Rpar Ω ∧
          (∀ z ∈ Ω, (Rpar z).adjoint * Rpar z = (1 : M₈) ∧
            Rpar z * (Rpar z).adjoint = (1 : M₈) ∧
            fderiv ℝ Rpar z (z.1, (0 : E4)) =
              -((∑ i : Fin 4, z.1 i • Γ i z) * Rpar z)) ∧
          (∀ y ∈ Y, Rpar (0, y) = (1 : M₈)) ∧
          (∀ j, ContDiffOn ℝ ∞ (U j) Ω) ∧
          (∀ z : Z, U 0 z = aVol z.1 • Rpar z) ∧
          (∀ (j : ℕ) (z : Z),
            U (j + 1) z = aVol z.1 • (Rpar z * (-∫ s in (0 : ℝ)..1, (s ^ j) •
              ((Rpar (s • z.1, z.2)).adjoint *
                (((aVol (s • z.1))⁻¹ : ℝ) • Pnorm (U j) (s • z.1, z.2)))))) ∧
          let T := fun (Q : Z → M₈) (z : Z) =>
            fderiv ℝ Q z (z.1, (0 : E4)) +
              (∑ i : Fin 4, z.1 i • Γ i z) * Q z + δ z.1 • Q z
          (∀ z ∈ Ω, T (U 0) z = 0) ∧
          (∀ (j : ℕ) z, z ∈ Ω →
            T (U (j + 1)) z + ((j + 1 : ℕ) : ℝ) • U (j + 1) z = -Pnorm (U j) z) ∧
          let kernel := fun (Q : Z → M₈) (w : Z) =>
            (G w.1).comp (Xiᵢ.comp ((Q (Linv w)).comp (Xiₗ.comp (H w.2))))
          (∀ j, ContDiffOn ℝ ∞ (kernel (U j)) V ∧
            ContDiffOn ℝ ∞ (kernel (Pnorm (U j))) V) ∧
          (∀ y ∈ Y, kernel (U 0) (y, y) = P (p y)) ∧
          (∀ (j : ℕ) (w : Z), w ∈ V → ∀ v : Famb,
            P (p w.1) (kernel (U j) w v) = kernel (U j) w v ∧
            kernel (U j) w (P (p w.2) v) = kernel (U j) w v) ∧
          (∀ (Q : Z → M₈), ContDiffOn ℝ ∞ Q Ω → ∀ w ∈ V, ∀ v : Famb,
            let column := fun x : E4 => kernel Q (x, w.2) v
            Dp (Dp column) w.1 = kernel (Pnorm Q) w v) ∧
          ∃ (χ : Z → ℝ),
            ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ V ∧
            (∀ w, 0 ≤ χ w ∧ χ w ≤ 1) ∧
            (∀ y : S4, weight y ≠ 0 →
              ∃ b ∈ Y, p b = y ∧ χ (b, b) = 1) ∧
            (∀ j w, coeff j (p w.1, p w.2) = χ w • kernel (U j) w) ∧
            (∀ (j : ℕ) (w : S4 × S4), w ∉ (Set.range p ×ˢ Set.range p) → coeff j w = 0)
  let keep (c : Bool) (y₀ : E4) (O : Set E4) (r R : ℝ)
      (F : Coord → E4) (Linv : Coord → Coord) : Prop :=
    let Ω := Metric.ball (0 : E4) r ×ˢ Metric.ball y₀ R
    let S := fun z : Coord => (F z,z.2)
    let V := S '' Ω
    ∃ (q : Sphere) (N : Coord → Sphere) (Ac : Bool → Fin 4 → E4 → ChartMap) (Bc : Bool → E4 → ChartMap)
      (G : E4 → ChartPair →L[ℂ] Ambient n) (H : E4 → Ambient n →L[ℂ] ChartPair)
      (U : ℕ → Coord → NormalMap),
      O = sphereMap c ⁻¹' (plusBase E q q ∩ minusBase E q q) ∧
      (∀ z, F z = chartRead c (N z)) ∧
      (∀ y ∈ Metric.ball y₀ R, S (0,y) = (y,y)) ∧
      let Dp := chartDirac Ac Bc G H
      let Q := liftedNormalCoefficient G H Linv U
      (∀ (a : ℝ), 0 < a →
        ∀ (K Bnd : Set Coord), IsCompact K → K ⊆ V → Bnd ⊆ K →
          (∀ w ∈ K, physicalAngle (chartPairToSphere c w) ≤ a) →
          (∀ w ∈ Bnd, a ^ 2 / 16 ≤ coordinatePhase c w) →
          ∀ (χ : Coord → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ K →
            (∀ w, 0 ≤ χ w ∧ χ w ≤ 1) →
            (∀ w : Coord, w ∉ Bnd →
              (fun x : E4 => χ (x,w.2)) =ᶠ[𝓝 w.1] (fun _ => χ w)) →
            physicalFinish Dnat P c y₀ R Dp Q K a χ) ∧
      (∀ (weight : Sphere → ℝ) (K : Set Coord) (a : ℝ) (χ : Coord → ℝ),
        physicalFinish Dnat P c y₀ R Dp Q K a χ →
        ContDiff ℝ ∞ χ → tsupport χ ⊆ V → (∀ w, 0 ≤ χ w ∧ χ w ≤ 1) →
        (∀ y : Sphere, weight y ≠ 0 →
          ∃ b ∈ Metric.ball y₀ R, sphereMap c b = y ∧ χ (b,b) = 1) →
        localOutput q c y₀ r R weight (fun j => liftPhysical c (fun w => χ w • Q j w)))
  have hFinite :=
    S4FiniteCenterHeatCutoffs.actual_finite_center_caps_have_one_radial_cutoff_and_a_smooth_right_partition
      keep (by
        intro q
        obtain ⟨c, y₀, hq, hy₀⟩ := hCover q
        let O := sphereMap c ⁻¹' (plusBase E q q ∩ minusBase E q q)
        obtain ⟨hO, Ac, Bc, hAcSmooth, hBcSmooth, hAc, hBc,
          G, H, hG, hH, hHG, hGH, hGValues, hHValues, _⟩ := hAtlas q q c
        obtain ⟨r, R, N, hr, hrπ, hR, hN, hVOpen, hFSmooth, hV, hPhysical, hDiag,
          Linv, Γ, Pnorm, Rpar, U, hInvSmooth, hInv, hInvBack,
          hΓSmooth, hΓSkew, hΓValues, hPnormSmooth, hRparSmooth, hRparTransport, hRparDiag,
          hUCoeffSmooth, hUZero, hURecurrence, hTZero, hTRecurrence,
          hKernelSmooth, hKernelDiag, hKernelProject, hDpSquare, _, _, hVSubset, _,
          hFinish, _⟩ :=
          S4ActualLiftOfTheSameNativeHeatCutoff.the_same_native_normal_cutoff_extends_to_the_actual_global_physical_heat_patch
            E A hA hLeibniz hMetric n IP IM JP JM XiAmb P hJP hJM hProjection
            hIP hIM hJPSmooth hJMSmooth q q c Ac Bc hAcSmooth hBcSmooth hAc hBc
            G H hG hH hHG hGH hGValues hHValues y₀ hy₀
        let F : Coord → E4 := fun z => chartRead c (N z)
        have hCap :=
          S4SamePhysicalNormalCapReadback.the_same_native_normal_coordinates_supply_the_exact_spherical_cap_and_chart_range
            c r hr hrπ O (Metric.ball y₀ R) N F hN
            (fun z hz => ⟨(hPhysical z hz).1, (hPhysical z hz).2.2.1⟩)
        refine ⟨c, y₀, O, r, R, F, Linv, hq, ?_, ?_⟩
        · refine ⟨hr, hrπ, hR, hO, hVOpen, hFSmooth, hV, ?_, hInvSmooth, hInv, hInvBack, ?_⟩
          · intro z hz
            exact ⟨(hPhysical z hz).1, (hPhysical z hz).2.1, (hPhysical z hz).2.2.2⟩
          · intro v hv x hx
            exact (hCap v hv).2.2.1 hx
        · refine ⟨q, N, Ac, Bc, G, H, U, rfl, (fun _ => rfl), hDiag, hFinish, ?_⟩
          intro weight K a χ hCutoff hχSmooth hχSupport hχRange hSeed
          obtain ⟨_, _, hReadback, _, _, _⟩ := hCutoff
          refine ⟨hr, hrπ, hR, hq, hy₀, hO, Ac, Bc, hAcSmooth, hBcSmooth, hAc, hBc,
            G, H, hG, hH, hHG, hGH, hGValues, hHValues, N, hN,
            hVOpen, hVSubset, hFSmooth, hV, hPhysical, hDiag,
            Linv, Γ, Pnorm, Rpar, U, hInvSmooth, hInv, hInvBack,
            hΓSmooth, hΓSkew, hΓValues, hPnormSmooth, hRparSmooth, hRparTransport, hRparDiag,
            hUCoeffSmooth, hUZero, hURecurrence, hTZero, hTRecurrence,
            hKernelSmooth, hKernelDiag, hKernelProject, hDpSquare,
            χ, hχSmooth, hχSupport, hχRange, hSeed, hReadback, ?_⟩
          intro j w hw
          change ¬ (w.1 ∈ Set.range (sphereMap c) ∧ w.2 ∈ Set.range (sphereMap c)) at hw
          exact if_neg hw)
  run_tac do liftM (recordBoundary "B686_B685_B687_SAME_POINT_CENTERED_NORMAL_DATA_AND_ARBITRARY_FINISH")
  obtain ⟨k, c, y₀, O, r, R₀, F, Linv, hGeom, a, β, ξ, ρ, χ, ha, haπ, hRadius, _, _,
    hXiRadii, hRhoSmooth, hRhoSupport, hRhoRange, hPartition, _, hCutoffs, _, _, hβZero, _, _⟩ :=
      hFinite
  run_tac do liftM (recordBoundary "B662_ONE_COMMON_PHYSICAL_RADIUS_AND_SAME_RIGHT_PARTITION")
  have hPatch (i : Fin k) :
      ∃ (U : ℕ → Sphere × Sphere → KernelMap n) (R : TimeKernel n) (Ci : ℝ),
        LocalPatchProperties Dnat P (ρ i) a (m+2) U R Ci ∧
          ∃ (q : Sphere) (c' : Bool) (y' : E4) (r' R' : ℝ), localOutput q c' y' r' R' (ρ i) U := by
    obtain ⟨g, hkeep⟩ := hGeom i
    obtain ⟨hr, _, hR, _, _, _, _, hPhysical, _, _, _, _⟩ := g
    obtain ⟨q, _, Ac, Bc, G, H, U, _, _, hDiag, hFinish, hRetain⟩ := hkeep
    let Y := Metric.ball (y₀ i) (R₀ i)
    let Ω := Metric.ball (0 : E4) (r i) ×ˢ Y
    let S := fun z : Coord => (F i z, z.2)
    let V := S '' Ω
    let K := S '' (Metric.closedBall (0 : E4) a ×ˢ Metric.closedBall (y₀ i) (ξ i).rOut)
    let Bnd := S '' ((Metric.closedBall (0 : E4) a \ Metric.ball (0 : E4) (a/2)) ×ˢ
      Metric.closedBall (y₀ i) (ξ i).rOut)
    obtain ⟨hKCompact, hKV, _, _, hBndK, hBndLower, hχSmooth, hχSupport, hχRange,
        hχFormula, _, hχFlat⟩ := hCutoffs i
    have hRout : (ξ i).rOut < R₀ i := by
      rw [(hXiRadii i).2]
      linarith
    have hWithin (w : Coord) (hw : w ∈ K) : physicalAngle (chartPairToSphere (c i) w) ≤ a := by
      obtain ⟨z, hz, rfl⟩ := hw
      have hz1 : z.1 ∈ Metric.closedBall (0 : E4) a := hz.1
      have hz2 : z.2 ∈ Metric.closedBall (y₀ i) (ξ i).rOut := hz.2
      have hzΩ : z ∈ Ω :=
        ⟨Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz1).trans_lt (hRadius i)),
          Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz2).trans_lt hRout)⟩
      have hn : ‖z.1‖ ≤ a := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hz1
      have h := (hPhysical z hzΩ).2.2
      change physicalAngle (chartPairToSphere (c i) (S z)) ^ 2 / 4 = ‖z.1‖ ^ 2 / 4 at h
      apply le_of_sq_le_sq _ ha.le
      have hpow : ‖z.1‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      linarith
    have hPhaseLower (w : Coord) (hw : w ∈ Bnd) : a ^ 2 / 16 ≤ coordinatePhase (c i) w := by
      have h := hBndLower w hw
      change (a/2)^2 ≤ physicalAngle (chartPairToSphere (c i) w)^2 at h
      unfold coordinatePhase
      nlinarith
    have hSeed (y : Sphere) (hy : ρ i y ≠ 0) :
        ∃ b ∈ Y, sphereMap (c i) b = y ∧ χ i (b,b) = 1 := by
      have hs : y ∈ tsupport (ρ i) := subset_tsupport _ hy
      obtain ⟨b, hb, rfl⟩ := hRhoSupport i hs
      have hbY : b ∈ Y := Metric.mem_ball.mpr
        (lt_of_lt_of_le (Metric.mem_ball.mp hb) (by linarith : R₀ i / 3 ≤ R₀ i))
      have hDiagV : (b,b) ∈ V := by
        refine ⟨(0,b), ⟨Metric.mem_ball_self hr,hbY⟩, ?_⟩
        exact hDiag b hbY
      have hξ : ξ i b = 1 := (ξ i).one_of_mem_closedBall (by
        rw [(hXiRadii i).1]
        exact Metric.ball_subset_closedBall hb)
      have hχ := hχFormula (b,b) hDiagV
      change χ i (b,b) = β ((physicalAngle (sphereMap (c i) b,sphereMap (c i) b))^2) * ξ i b at hχ
      rw [physicalAngle_diagonal, zero_pow (by decide : (2 : ℕ) ≠ 0), hβZero, hξ, mul_one] at hχ
      exact ⟨b,hbY,rfl,hχ⟩
    let Q := liftedNormalCoefficient G H (Linv i) U
    let coeff (j : ℕ) := liftPhysical (c i) (fun w => χ i w • Q j w)
    have hCutoff := hFinish a ha K Bnd hKCompact hKV hBndK hWithin hPhaseLower
      (χ i) hχSmooth hχSupport hχRange hχFlat
    obtain ⟨R, Ci, hPatchProps⟩ := finishedPatchValues Dnat P (c i) (y₀ i) (R₀ i)
      (chartDirac Ac Bc G H) Q K a (χ i) (m+2) (ρ i) hCutoff hSeed
    exact ⟨coeff, R, Ci, hPatchProps, q, c i, y₀ i, r i, R₀ i,
      hRetain (ρ i) K a (χ i) hCutoff hχSmooth (hχSupport.trans hKV) hχRange hSeed⟩
  classical
  choose Uloc R Cpart hSelected using hPatch
  let hLocal (i : Fin k) := (hSelected i).1
  let hJets (i : Fin k) := (hSelected i).2
  run_tac do liftM (recordBoundary "EXACT_SAME_NORMAL_JETS_AND_CUTOFF_READBACK_FOR_CHOSEN_ULOC")
  let L (i : Fin k) := patchHeat (m+2) (Uloc i)
  let LD (i : Fin k) := patchHeatDerivative (m+2) (Uloc i)
  let C₀ := ∑ i : Fin k, Cpart i
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg (fun i _ => (hLocal i).nonnegative)
  have hPart (i : Fin k) : Cpart i ≤ C₀ :=
    Finset.single_le_sum (f := Cpart) (fun j _ => (hLocal j).nonnegative) (Finset.mem_univ i)
  have hLocalBounds (i : Fin k) (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1)
      (w : Sphere × Sphere) (v : Ambient n) :
      ‖L i t w v‖ ≤ C₀ * physicalGaussian t w * ‖v‖ ∧
      ‖L i t w v - physicalGaussian t w • Uloc i 0 w v‖ ≤ C₀ * t * physicalGaussian t w * ‖v‖ ∧
      ‖R i t w v‖ ≤ C₀ * (physicalGaussian t w * t ^ (m+2) +
        (t ^ 3)⁻¹ * Real.exp (-(a ^ 2 / 16) / t)) * ‖v‖ := by
    have hg : 0 ≤ physicalGaussian t w := by unfold physicalGaussian; positivity
    have htail : 0 ≤ physicalGaussian t w * t ^ (m+2) +
        (t ^ 3)⁻¹ * Real.exp (-(a ^ 2 / 16) / t) := by positivity
    obtain ⟨hL, hApprox, hResidual⟩ := (hLocal i).bounded t ht ht₁ w v
    have scale (s : ℝ) (hs : 0 ≤ s) : Cpart i * s * ‖v‖ ≤ C₀ * s * ‖v‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hPart i) hs) (norm_nonneg _)
    refine ⟨hL.trans (scale _ hg), ?_, hResidual.trans (scale _ htail)⟩
    have hab := scale (t * physicalGaussian t w) (mul_nonneg ht.le hg)
    rw [← mul_assoc (Cpart i), ← mul_assoc C₀] at hab
    exact hApprox.trans hab
  run_tac do liftM (recordBoundary "B685_LITERAL_POLYNOMIALS_AT_M_PLUS_TWO_WITH_SAME_CUTOFFS")
  let q := sphereMap false (0 : E4)
  obtain ⟨_, Ac, Bc, hAcSmooth, hBcSmooth, hAc, hBc,
      G, H, hG, hH, hHG, hGH, hGValues, hHValues, _⟩ := hAtlas q q false
  obtain ⟨hUSmooth, hUDiag, hKSmooth, hKEvolution, hMainBound, C₁, hC₁, hErrBound⟩ :=
    S4FinitePhysicalHeatPatchAssembly.actual_finite_center_heat_patches_glue_to_one_native_parametrix
      E A hA hLeibniz hMetric n IP IM JP JM XiAmb P hJP hJM hProjection
      hIP hIM hJPSmooth hJMSmooth q q false Ac Bc hAcSmooth hBcSmooth hAc hBc
      G H hG hH hHG hGH hGValues hHValues
      k (m+2) a ha ρ hRhoSmooth (fun i y => (hRhoRange i y).1) hPartition L LD R
      (fun i => Uloc i 0) (fun i => (hLocal i).coefficientSmooth 0)
      (fun i => (hLocal i).diagonal) (fun i => (hLocal i).heatSmooth)
      (fun i => (hLocal i).project)
      (fun i t ht w hw => ⟨((hLocal i).outside t w ht hw).1, ((hLocal i).outside t w ht hw).2.2⟩)
      (fun i => (hLocal i).residual) C₀ hC₀ hLocalBounds
  run_tac do liftM (recordBoundary "B666_SAME_FINITE_K_KD_ERR_U_AND_GLOBAL_BOUNDS")
  refine ⟨k, a, ρ, Uloc, R, C₀, C₁, ha, haπ, hC₀, hC₁, hRhoSmooth, hRhoRange, hPartition,
    (fun i => (hLocal i).coefficientSmooth), (fun i => (hLocal i).diagonal),
    hJets, (fun i => (hLocal i).joint), (fun i => (hLocal i).outside), hUSmooth, hUDiag, hKSmooth,
    hKEvolution, ?_⟩
  intro t ht ht₁ w v
  exact ⟨(hMainBound t ht ht₁ w v).1, (hMainBound t ht ht₁ w v).2, hErrBound t ht ht₁ w v⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeRadialHeatFamilyWithPhysicalJets

import KnotHolonomy.ProofExecution20261113.S4ActualPhysicalGaussianCutoffPatch
import KnotHolonomy.ProofExecution20261113.S4OriginalAngularCutoffInNativeNormalChart
import KnotHolonomy.ProofExecution20261113.S4LiftPhysicalHeatPatch
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Normed.Lp.PiLp

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped Interval Pointwise BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option debug.skipKernelTC false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal
namespace KnotHolonomy.ProofExecution20261113.S4ActualLiftOfTheSameNativeHeatCutoff

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B685:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_1b9a0c79d109_B685_BOUNDARIES.log" .append (fun out => out.putStrLn message)
  else if (cwd.parent.bind fun path => path.fileName) == some "B685" then
    IO.FS.withFile "B685_RESIDENT_BOUNDARIES.log" .append (fun out => out.putStrLn message)

run_cmd recordBoundary "BEGIN"

section ChartAssembly

variable {X F : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace E4 X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]

private abbrev PairModel := (𝓘(ℝ, E4)).prod (𝓘(ℝ, E4))
private abbrev Mat := F →L[ℂ] F
private abbrev Coord := E4 × E4

private def pairMap (p : E4 → X) (w : Coord) : X × X := (p w.1, p w.2)

private def pairRead (read : X → E4) (q : X × X) : Coord := (read q.1, read q.2)

private def pairDomain (p : E4 → X) : Set (X × X) := range p ×ˢ range p

private def liftField (p : E4 → X) (read : X → E4) (f : Coord → @Mat F _ _) (q : X × X) :
    @Mat F _ _ := by
  classical
  exact if q.1 ∈ range p ∧ q.2 ∈ range p then f (read q.1, read q.2) else 0

private structure ChartLaws (p : E4 → X) (read : X → E4) : Prop where
  continuousPair : Continuous (pairMap p)
  openDomain : IsOpen (pairDomain p)
  smoothRead : ContMDiffOn PairModel 𝓘(ℝ, Coord) ∞ (pairRead read) (pairDomain p)
  readPair : ∀ w : Coord, pairRead read (pairMap p w) = w
  writePair : ∀ q ∈ pairDomain p, pairMap p (pairRead read q) = q

omit [TopologicalSpace X] [T2Space X] [ChartedSpace E4 X] [NormedSpace ℝ F] in
private theorem liftField_inside (p : E4 → X) (read : X → E4) (f : Coord → @Mat F _ _)
    {q : X × X} (hq : q ∈ pairDomain p) : liftField p read f q = f (pairRead read q) := by
  classical
  exact ite_eq_left hq

omit [TopologicalSpace X] [T2Space X] [ChartedSpace E4 X] [NormedSpace ℝ F] in
private theorem liftField_outside (p : E4 → X) (read : X → E4) (f : Coord → @Mat F _ _)
    {q : X × X} (hq : q ∉ pairDomain p) : liftField p read f q = 0 := by
  classical
  exact ite_eq_right hq

omit [T2Space X] [NormedSpace ℝ F] in
private theorem liftField_readout {p : E4 → X} {read : X → E4} (hc : ChartLaws p read)
    (f : Coord → @Mat F _ _) (w : Coord) : liftField p read f (pairMap p w) = f w := by
  have hdom : pairMap p w ∈ pairDomain p := ⟨mem_range_self w.1, mem_range_self w.2⟩
  rw [liftField_inside p read f hdom, hc.readPair]

omit [T2Space X] [NormedSpace ℝ F] in
private theorem liftField_supported {p : E4 → X} {read : X → E4} (hc : ChartLaws p read)
    {K : Set Coord} {f : Coord → @Mat F _ _} (hzero : ∀ w ∉ K, f w = 0)
    {q : X × X} (hq : q ∉ pairMap p '' K) : liftField p read f q = 0 := by
  by_cases hd : q ∈ pairDomain p
  · rw [liftField_inside p read f hd]
    exact hzero _ (fun hm => hq ⟨_, hm, hc.writePair q hd⟩)
  · exact liftField_outside p read f hd

private theorem liftField_smooth {p : E4 → X} {read : X → E4} (hc : ChartLaws p read)
    {K : Set Coord} (hK : IsCompact K) {f : Coord → @Mat F _ _}
    (hf : ContDiff ℝ ∞ f) (hzero : ∀ w ∉ K, f w = 0) :
    ContMDiff PairModel 𝓘(ℝ, @Mat F _ _) ∞ (liftField p read f) := by
  intro q
  by_cases hq : q ∈ pairDomain p
  · have hs := (hf.contMDiff.comp_contMDiffOn hc.smoothRead).contMDiffAt
      (hc.openDomain.mem_nhds hq)
    apply hs.congr_of_eventuallyEq
    filter_upwards [hc.openDomain.mem_nhds hq] with z hz
    exact liftField_inside p read f hz
  · have hOutside : q ∉ pairMap p '' K := by
      rintro ⟨w, _, rfl⟩
      exact hq ⟨mem_range_self w.1, mem_range_self w.2⟩
    have hn : ∀ᶠ z in 𝓝 q, z ∉ pairMap p '' K :=
      (hK.image hc.continuousPair).isClosed.isOpen_compl.mem_nhds hOutside
    exact contMDiffAt_const.congr_of_eventuallyEq
      (hn.mono (fun _ hn' => liftField_supported hc hzero hn'))

omit [NormedSpace ℝ F] in
private theorem liftField_time_continuous {p : E4 → X} {read : X → E4} (hc : ChartLaws p read)
    {K : Set Coord} (hK : IsCompact K) {f : ℝ → Coord → @Mat F _ _}
    (hf : ContinuousOn (fun z : ℝ × Coord => f z.1 z.2) (Ioi (0 : ℝ) ×ˢ univ))
    (hzero : ∀ t, 0 < t → ∀ w ∉ K, f t w = 0) :
    ContinuousOn (fun z : ℝ × (X × X) => liftField p read (f z.1) z.2)
      {z : ℝ × (X × X) | 0 < z.1} := by
  let T := {z : ℝ × (X × X) | 0 < z.1}
  have hT : IsOpen T := isOpen_Ioi.preimage continuous_fst
  apply ContinuousOn.congr (s := T)
    (f := fun z : ℝ × (X × X) => liftField p read (f z.1) z.2)
    ?_ (fun _ _ => rfl)
  intro z hz
  have ht : 0 < z.1 := hz
  apply ContinuousAt.continuousWithinAt
  by_cases hq : z.2 ∈ pairDomain p
  · have hRead := (hc.smoothRead.contMDiffAt (hc.openDomain.mem_nhds hq)).continuousAt
    have hPair : ContinuousAt (fun w : ℝ × (X × X) => (w.1, pairRead read w.2)) z :=
      continuous_fst.continuousAt.prodMk (hRead.comp continuous_snd.continuousAt)
    have hz' : (z.1, pairRead read z.2) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Coord) :=
      ⟨ht, mem_univ _⟩
    have hn := hf.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hz')
    have hComp : ContinuousAt (fun w : ℝ × (X × X) => f w.1 (pairRead read w.2)) z :=
      ContinuousAt.comp_of_eq (f := fun w : ℝ × (X × X) => (w.1, pairRead read w.2))
        hn hPair rfl
    apply hComp.congr_of_eventuallyEq
    filter_upwards [(hc.openDomain.preimage continuous_snd).mem_nhds hq] with w hw
    exact liftField_inside p read (f w.1) (show w.2 ∈ pairDomain p from hw)
  · have hOutside : z.2 ∉ pairMap p '' K := by
      rintro ⟨w, _, hw⟩
      exact hq (hw ▸ ⟨mem_range_self w.1, mem_range_self w.2⟩)
    have hzK : ∀ᶠ y in 𝓝 z, y.2 ∉ pairMap p '' K :=
      ((hK.image hc.continuousPair).isClosed.isOpen_compl.preimage
        (continuous_snd : Continuous (Prod.snd : ℝ × (X × X) → _))).mem_nhds hOutside
    have hzT : ∀ᶠ y in 𝓝 z, y ∈ T := hT.mem_nhds hz
    apply (continuousAt_const (y := (0 : @Mat F _ _))).congr_of_eventuallyEq
    filter_upwards [hzK, hzT] with y hyK hyT
    exact liftField_supported hc (hzero y.1 hyT) hyK

private def sqPhase (p : E4 → X) (d : X × X → ℝ) (w : Coord) : ℝ :=
  d (pairMap p w) ^ 2 / 4

private def physicalGaussian (d : X × X → ℝ) (t : ℝ) (q : X × X) : ℝ :=
  ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(d q ^ 2) / (4 * t))

private def coordinateGaussian (p : E4 → X) (d : X × X → ℝ) (t : ℝ) (w : Coord) : ℝ :=
  ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(sqPhase p d w) / t)

omit [TopologicalSpace X] [T2Space X] [ChartedSpace E4 X] in
private theorem gaussian_readout (p : E4 → X) (d : X × X → ℝ) (t : ℝ) (w : Coord) :
    physicalGaussian d t (pairMap p w) = coordinateGaussian p d t w := by
  unfold physicalGaussian coordinateGaussian sqPhase
  congr 2
  simp only [neg_div, div_div]

omit [T2Space X] [ChartedSpace E4 X] in
private theorem physicalGaussian_continuous (d : X × X → ℝ) (hd : Continuous d) :
    ContinuousOn (fun z : ℝ × (X × X) => physicalGaussian d z.1 z.2)
      {z : ℝ × (X × X) | 0 < z.1} := by
  let T := {z : ℝ × (X × X) | 0 < z.1}
  have ht : Continuous (Prod.fst : ℝ × (X × X) → ℝ) := continuous_fst
  have hd' : Continuous (fun z : ℝ × (X × X) => d z.2) := hd.comp continuous_snd
  have hDen : Continuous (fun z : ℝ × (X × X) => 4 * Real.pi * z.1) :=
    continuous_const.mul ht
  have hsDen : ∀ z ∈ T, (4 * Real.pi * z.1) ^ 2 ≠ 0 := by
    intro z hz
    have hz' : 0 < z.1 := hz
    exact ne_of_gt (by positivity)
  have hFour : ∀ z ∈ T, (4 : ℝ) * z.1 ≠ 0 := by
    intro z hz
    have hz' : 0 < z.1 := hz
    exact ne_of_gt (by positivity)
  have hexp : ContinuousOn (fun z : ℝ × (X × X) => -(d z.2 ^ 2) / (4 * z.1)) T :=
    (hd'.pow 2).neg.continuousOn.div (continuous_const.mul ht).continuousOn hFour
  exact ((hDen.pow 2).continuousOn.inv₀ hsDen).mul (Real.continuous_exp.comp_continuousOn hexp)

omit [TopologicalSpace X] [T2Space X] [ChartedSpace E4 X] in
private theorem cutoff_sum_commute (χ : ℝ) (U : ℕ → @Mat F _ _) (wgt : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (wgt j) • (χ • U j)) =
      χ • (∑ j ∈ Finset.range (k + 1), wgt j • U j) := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm (wgt j) χ (U j)

end ChartAssembly


section PatchAssembly

variable {X F : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace E4 X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]

private def squareLift (p : E4 → X) (read : X → E4) (O : Set E4) (P : X → @Mat F _ _)
    (Dp : (E4 → F) → E4 → F) (Dnat : (X → F) → X → F) : Prop :=
    let Z := Coord
    let M := @Mat F _ _
    let I := PairModel
    let toSphere := pairMap p
    ∀ (K : Set Z), IsCompact K → K ⊆ O ×ˢ O →
      ∀ (k dk r : ℝ → Z → M),
      (∀ (t : ℝ), 0 < t → ∀ v : F, ContDiff ℝ ∞ (fun w : Z => k t w v)) →
      (∀ (t : ℝ), 0 < t → ∀ w : Z, w ∉ K → k t w = 0 ∧ dk t w = 0 ∧ r t w = 0) →
      (∀ (t : ℝ), 0 < t → ∀ (w : Z) (v : F),
        P (p w.1) (k t w v) = k t w v ∧ k t w (P (p w.2) v) = k t w v) →
      (∀ (t : ℝ), 0 < t → ∀ (w : Z) (v : F),
        HasDerivAt (fun s : ℝ => k s w v) (dk t w v) t ∧
        dk t w v + Dp (Dp (fun x : E4 => k t (x, w.2) v)) w.1 = r t w v) →
      let lift := fun (a : ℝ → Z → M) (t : ℝ) (w : X × X) => by
        classical
        exact if w.1 ∈ Set.range p ∧ w.2 ∈ Set.range p then
          a t (read w.1, read w.2) else 0
      let L := lift k
      let LD := lift dk
      let R := lift r
      let KG := toSphere '' K
      IsCompact KG ∧
      (∀ (t : ℝ) (w : Z), L t (toSphere w) = k t w ∧
        LD t (toSphere w) = dk t w ∧ R t (toSphere w) = r t w) ∧
      (∀ (t : ℝ), 0 < t → ∀ w : X × X, w ∉ KG →
        L t w = 0 ∧ LD t w = 0 ∧ R t w = 0) ∧
      (∀ (t : ℝ), 0 < t → ∀ v : F,
        ContMDiff I 𝓘(ℝ, F) ∞ (fun w : X × X => L t w v) ∧
        ∀ y : X,
          ContMDiff (𝓘(ℝ, E4)) 𝓘(ℝ, F) ∞ (fun x : X => L t (x,y) v) ∧
          tsupport (fun x : X => L t (x,y) v) ⊆ {x : X | (x,y) ∈ KG}) ∧
      (∀ (t : ℝ), 0 < t → ∀ (w : X × X) (v : F),
        P w.1 (L t w v) = L t w v ∧ L t w (P w.2 v) = L t w v) ∧
      ∀ (t : ℝ), 0 < t → ∀ (w : X × X) (v : F),
        HasDerivAt (fun s : ℝ => L s w v) (LD t w v) t ∧
        LD t w v + Dnat (Dnat (fun x : X => L t (x, w.2) v)) w.1 = R t w v


private def finishClaim (p : E4 → X) (physicalRead : X → E4) (d : X × X → ℝ)
    (P : X → @Mat F _ _) (Dp : (E4 → F) → E4 → F) (Dnat : (X → F) → X → F)
    (Y : Set E4) (U : ℕ → Coord → @Mat F _ _)
    (K : Set Coord) (a : ℝ) (χ : Coord → ℝ) : Prop :=
    let Z := Coord
    let I := PairModel
    let toSphere := pairMap p
               let M := F →L[ℂ] F
               let Kglob := toSphere '' K
               let lift (f : Z → M) (q : X × X) : M := by
                 classical
                 exact if q.1 ∈ Set.range p ∧ q.2 ∈ Set.range p then
                   f (physicalRead q.1, physicalRead q.2) else 0
               let coeff (j : ℕ) : X × X → M := lift (fun w => χ w • U j w)
               IsCompact Kglob ∧
               (∀ j v, ContMDiff I 𝓘(ℝ, F) ∞ (fun q : X × X => coeff j q v)) ∧
               (∀ (j : ℕ) (w : Z), coeff j (toSphere w) = χ w • U j w) ∧
               (∀ (j : ℕ) (q : X × X), q ∉ Kglob → coeff j q = 0) ∧
               (∀ y ∈ Y, χ (y,y) = 1 → coeff 0 (p y,p y) = P (p y)) ∧
               ∀ k : ℕ,
               let poly := fun (t : ℝ) (q : X × X) =>
                 ∑ j ∈ Finset.range (k+1), (t ^ j) • coeff j q
               let L := fun (t : ℝ) (q : X × X) => physicalGaussian d t q • poly t q
               let LD := fun (t : ℝ) (q : X × X) => physicalGaussian d t q •
                 (((-2) / t + d q ^ 2 / (4 * t ^ 2)) • poly t q +
                   ∑ j ∈ Finset.range (k+1), ((j : ℝ) * t ^ (j-1)) • coeff j q)
               ∃ Rloc : ℝ → Z → M,
               let Rglob := fun t : ℝ => lift (Rloc t)
               (∀ (t : ℝ), 0 < t → ∀ (w : Z) (v : F),
                 let loc := fun (s : ℝ) (w' : Z) =>
                   χ w' • (coordinateGaussian p d s w' • (∑ j ∈ Finset.range (k+1), (s ^ j) • U j w'))
                 L t (toSphere w) = loc t w ∧
                 Rglob t (toSphere w) = Rloc t w ∧
                 LD t (toSphere w) v + Dp (Dp (fun x : E4 => loc t (x,w.2) v)) w.1 = Rloc t w v) ∧
               (∀ (t : ℝ), 0 < t → ∀ v : F,
                 ContMDiff I 𝓘(ℝ, F) ∞ (fun q : X × X => L t q v) ∧
                 ∀ y : X, ContMDiff (𝓘(ℝ, E4)) 𝓘(ℝ, F) ∞ (fun x : X => L t (x,y) v)) ∧
               (∀ (J : ℝ → X × X → M), J = L ∨ J = LD ∨ J = Rglob →
                 ContinuousOn (fun z : ℝ × (X × X) => J z.1 z.2)
                   {z : ℝ × (X × X) | 0 < z.1}) ∧
               (∀ (t : ℝ), 0 < t → ∀ (q : X × X) (v : F),
                 P q.1 (L t q v) = L t q v ∧ L t q (P q.2 v) = L t q v ∧
                 (q ∉ Kglob ∨ a < d q → L t q = 0 ∧ LD t q = 0 ∧ Rglob t q = 0) ∧
                 HasDerivAt (fun s : ℝ => L s q v) (LD t q v) t ∧
                 LD t q v + Dnat (Dnat (fun x : X => L t (x,q.2) v)) q.1 = Rglob t q v) ∧
               ∃ B₀ : ℝ, 0 ≤ B₀ ∧
                 ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ (q : X × X) (v : F),
                   ‖L t q v‖ ≤ B₀ * physicalGaussian d t q * ‖v‖ ∧
                   ‖L t q v - physicalGaussian d t q • coeff 0 q v‖ ≤ B₀ * t * physicalGaussian d t q * ‖v‖ ∧
                   ‖Rglob t q v‖ ≤ B₀ * (physicalGaussian d t q * t ^ k +
                     (t ^ 3)⁻¹ * Real.exp (-(a ^ 2 / 16) / t)) * ‖v‖


private def originalCutoffTail (p : E4 → X) (d : X × X → ℝ)
    (P : X → @Mat F _ _) (Dp : (E4 → F) → E4 → F) (Y : Set E4) (V : Set Coord)
    (U residualCoeff : ℕ → Coord → @Mat F _ _) (symbol : (E4 → ℝ) → E4 → F → F) : Prop :=
    let Z := Coord
    let φ := sqPhase p d
    let gauss := coordinateGaussian p d
    ∀ (K Bnd : Set Z), IsCompact K → K ⊆ V → Bnd ⊆ K →
    ∀ (ε : ℝ), 0 < ε → (∀ w ∈ Bnd, ε ≤ φ w) →
    ∀ (χ : Z → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ K →
      (∀ w, 0 ≤ χ w ∧ χ w ≤ 1) →
      (∀ w : Z, w ∉ Bnd →
        (fun x : E4 => χ (x,w.2)) =ᶠ[𝓝 w.1] (fun _ => χ w)) →
    let M := F →L[ℂ] F
    let C₀ := fun (j : ℕ) (w : Z) => χ w • U j w
    let Ssym := symbol
    ∀ k : ℕ,
    let series := fun (t : ℝ) (w : Z) =>
      ∑ j ∈ Finset.range (k+1), (t ^ j) • U j w
    let raw := fun (t : ℝ) (w : Z) => gauss t w • series t w
    let Kχ := fun (t : ℝ) (w : Z) => χ w • raw t w
    let dotχ := fun (t : ℝ) (w : Z) => χ w • (gauss t w •
      (((-2) / t + φ w / t ^ 2) • series t w +
        ∑ j ∈ Finset.range (k+1), ((j : ℝ) * t ^ (j-1)) • U j w))
    let error := fun (t : ℝ) (w : Z) (v : F) =>
      let b := fun x : E4 => χ (x,w.2)
      let f := fun x : E4 => raw t (x,w.2) v
      Ssym b w.1 (Dp f w.1) + Dp (fun x : E4 => Ssym b x (f x)) w.1
    ∃ Rχ : ℝ → Z → M,
      (∀ j, ContDiff ℝ ∞ (C₀ j)) ∧
      (∀ y ∈ Y, χ (y,y) = 1 → C₀ 0 (y,y) = P (p y)) ∧
      (∀ (t : ℝ), 0 < t → ∀ w ∉ K, Kχ t w = 0 ∧ dotχ t w = 0 ∧ Rχ t w = 0) ∧
      (∀ (t : ℝ), 0 < t → ContDiff ℝ ∞ (Kχ t)) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × Z => Kχ z.1 z.2) (Ioi (0 : ℝ) ×ˢ Set.univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × Z => Rχ z.1 z.2) (Ioi (0 : ℝ) ×ˢ Set.univ) ∧
      (∀ (t : ℝ), 0 < t → ∀ (w : Z) (v : F),
        P (p w.1) (Kχ t w v) = Kχ t w v ∧
        Kχ t w (P (p w.2) v) = Kχ t w v ∧
        HasDerivAt (fun s : ℝ => Kχ s w v) (dotχ t w v) t ∧
        dotχ t w v + Dp (Dp (fun x : E4 => Kχ t (x,w.2) v)) w.1 = Rχ t w v ∧
        Rχ t w v = (χ w * (gauss t w * t ^ k)) • residualCoeff k w v + error t w v) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ (w : Z) (v : F),
          ‖Kχ t w v‖ ≤ C * gauss t w * ‖v‖ ∧
          ‖Kχ t w v - gauss t w • C₀ 0 w v‖ ≤ C * t * gauss t w * ‖v‖ ∧
          ‖Rχ t w v‖ ≤ C * (gauss t w * t ^ k + (t ^ 3)⁻¹ * Real.exp (-ε / t)) * ‖v‖

private def cutoffInputs (p : E4 → X) (d : X × X → ℝ) (P : X → @Mat F _ _)
    (Dp : (E4 → F) → E4 → F) (Y : Set E4) (U : ℕ → Coord → @Mat F _ _)
    (K : Set Coord) (a : ℝ) (χ : Coord → ℝ) : Prop :=
  let C₀ := fun (j : ℕ) (w : Coord) => χ w • U j w
  ∀ k : ℕ,
    let series := fun (t : ℝ) (w : Coord) =>
      ∑ j ∈ Finset.range (k + 1), (t ^ j) • U j w
    let gauss := coordinateGaussian p d
    let φ := sqPhase p d
    let heat := fun (t : ℝ) (w : Coord) => χ w • (gauss t w • series t w)
    let dot := fun (t : ℝ) (w : Coord) => χ w • (gauss t w •
      (((-2) / t + φ w / t ^ 2) • series t w +
        ∑ j ∈ Finset.range (k + 1), ((j : ℝ) * t ^ (j - 1)) • U j w))
    ∃ Rloc : ℝ → Coord → @Mat F _ _,
      (∀ j, ContDiff ℝ ∞ (C₀ j)) ∧
      (∀ y ∈ Y, χ (y,y) = 1 → C₀ 0 (y,y) = P (p y)) ∧
      (∀ t, 0 < t → ∀ w ∉ K, heat t w = 0 ∧ dot t w = 0 ∧ Rloc t w = 0) ∧
      (∀ t, 0 < t → ContDiff ℝ ∞ (heat t)) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × Coord => Rloc z.1 z.2) (Ioi (0 : ℝ) ×ˢ univ) ∧
      (∀ t, 0 < t → ∀ w v,
        P (p w.1) (heat t w v) = heat t w v ∧ heat t w (P (p w.2) v) = heat t w v ∧
        HasDerivAt (fun s : ℝ => heat s w v) (dot t w v) t ∧
        dot t w v + Dp (Dp (fun x : E4 => heat t (x,w.2) v)) w.1 = Rloc t w v) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ (w : Coord) (v : F),
          ‖heat t w v‖ ≤ C * gauss t w * ‖v‖ ∧
          ‖heat t w v - gauss t w • C₀ 0 w v‖ ≤ C * t * gauss t w * ‖v‖ ∧
          ‖Rloc t w v‖ ≤ C * (gauss t w * t ^ k +
            (t ^ 3)⁻¹ * Real.exp (-(a ^ 2 / 16) / t)) * ‖v‖

omit [TopologicalSpace X] [T2Space X] [ChartedSpace E4 X] in
private theorem use_original_cutoff
    (p : E4 → X) (d : X × X → ℝ)
    (P : X → @Mat F _ _) (Dp : (E4 → F) → E4 → F) (Y : Set E4) (V : Set Coord)
    (U residualCoeff : ℕ → Coord → @Mat F _ _) (symbol : (E4 → ℝ) → E4 → F → F)
    (hCut : originalCutoffTail p d P Dp Y V U residualCoeff symbol)
    (a : ℝ) (ha : 0 < a) (K Bnd : Set Coord)
    (hK : IsCompact K) (hKV : K ⊆ V) (hBK : Bnd ⊆ K)
    (hAnnulus : ∀ w ∈ Bnd, a ^ 2 / 16 ≤ sqPhase p d w)
    (χ : Coord → ℝ) (hχ : ContDiff ℝ ∞ χ) (hSupp : tsupport χ ⊆ K)
    (hOne : ∀ w, 0 ≤ χ w ∧ χ w ≤ 1)
    (hConst : ∀ w : Coord, w ∉ Bnd →
      (fun x : E4 => χ (x,w.2)) =ᶠ[𝓝 w.1] (fun _ => χ w)) :
    cutoffInputs p d P Dp Y U K a χ := by
  have heps : 0 < a ^ 2 / 16 := by positivity
  intro k
  obtain ⟨Rloc, hCSm, hCDiag, hZero, hSm, _, hRSm, hEq, hBounds⟩ :=
    hCut K Bnd hK hKV hBK (a ^ 2 / 16) heps hAnnulus χ hχ hSupp hOne hConst k
  exact ⟨Rloc, hCSm, hCDiag, hZero, hSm, hRSm, fun t ht w v =>
    let h := hEq t ht w v
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, hBounds⟩

private theorem finish_assembly
    (p : E4 → X) (read : X → E4) (d : X × X → ℝ) (hd : Continuous d)
    (hc : ChartLaws p read) (O : Set E4) (P : X → @Mat F _ _)
    (Dp : (E4 → F) → E4 → F) (Dnat : (X → F) → X → F)
    (Y : Set E4) (U : ℕ → Coord → @Mat F _ _) (K : Set Coord) (a : ℝ) (χ : Coord → ℝ)
    (hK : IsCompact K) (hKO : K ⊆ O ×ˢ O)
    (hAngle : ∀ w ∈ K, d (pairMap p w) ≤ a) (hSupp : tsupport χ ⊆ K)
    (hLift : squareLift p read O P Dp Dnat)
    (hLocal : cutoffInputs p d P Dp Y U K a χ) : finishClaim p read d P Dp Dnat Y U K a χ := by
  let cut (j : ℕ) (w : Coord) : @Mat F _ _ := χ w • U j w
  let coeff (j : ℕ) := liftField p read (cut j)
  let KG := pairMap p '' K
  have hKGlob : IsCompact KG := hK.image hc.continuousPair
  have hCZero (j : ℕ) (w : Coord) (hw : w ∉ K) : cut j w = 0 := by
    have hχ : χ w = 0 := by
      by_contra hn
      exact hw (hSupp (subset_closure (show w ∈ Function.support χ from hn)))
    simp only [cut, hχ, zero_smul]
  have hCRead (j : ℕ) (w : Coord) : coeff j (pairMap p w) = cut j w :=
    liftField_readout hc (cut j) w
  have hCOff (j : ℕ) (q : X × X) (hq : q ∉ KG) : coeff j q = 0 :=
    liftField_supported hc (hCZero j) hq
  obtain ⟨_, hCSm, hDiag, _, _, _, _, _⟩ := hLocal 0
  have hCGlobal (j : ℕ) : ContMDiff PairModel 𝓘(ℝ, @Mat F _ _) ∞ (coeff j) :=
    liftField_smooth hc hK (hCSm j) (hCZero j)
  have hColumns (j : ℕ) (v : F) :
      ContMDiff PairModel 𝓘(ℝ, F) ∞ (fun q : X × X => coeff j q v) := by
    have heval : ContMDiff 𝓘(ℝ, @Mat F _ _) 𝓘(ℝ, F) ∞ (fun m : @Mat F _ _ => m v) :=
      ((ContinuousLinearMap.apply ℂ F v).restrictScalars ℝ).contDiff.contMDiff
    exact heval.comp (hCGlobal j)
  have hCDiag (y : E4) (hy : y ∈ Y) (hχ : χ (y,y) = 1) :
      coeff 0 (p y,p y) = P (p y) :=
    (hCRead 0 (y,y)).trans (hDiag y hy hχ)
  refine ⟨hKGlob, hColumns, hCRead, hCOff, hCDiag, ?_⟩
  intro k
  let poly (t : ℝ) (q : X × X) :=
    ∑ j ∈ Finset.range (k + 1), (t ^ j) • coeff j q
  let L (t : ℝ) (q : X × X) := physicalGaussian d t q • poly t q
  let LD (t : ℝ) (q : X × X) := physicalGaussian d t q •
    (((-2) / t + d q ^ 2 / (4 * t ^ 2)) • poly t q +
      ∑ j ∈ Finset.range (k + 1), ((j : ℝ) * t ^ (j - 1)) • coeff j q)
  let series (t : ℝ) (w : Coord) := ∑ j ∈ Finset.range (k + 1), (t ^ j) • U j w
  let loc (t : ℝ) (w : Coord) := χ w • (coordinateGaussian p d t w • series t w)
  let dot (t : ℝ) (w : Coord) := χ w • (coordinateGaussian p d t w •
    (((-2) / t + sqPhase p d w / t ^ 2) • series t w +
      ∑ j ∈ Finset.range (k + 1), ((j : ℝ) * t ^ (j - 1)) • U j w))
  obtain ⟨Rloc, _, _, hZero, hSm, hRCont, hLocalPt, C, hC, hBound⟩ := hLocal k
  let Rglob := fun (t : ℝ) => liftField p read (Rloc t)
  have hLocSm (t : ℝ) (ht : 0 < t) (v : F) :
      ContDiff ℝ ∞ (fun w : Coord => loc t w v) := by
    exact ((ContinuousLinearMap.apply ℂ F v).restrictScalars ℝ).contDiff.comp (hSm t ht)
  have hB663 := hLift K hK hKO loc dot Rloc hLocSm hZero
    (fun t ht w v => ⟨(hLocalPt t ht w v).1, (hLocalPt t ht w v).2.1⟩)
    (fun t ht w v => (hLocalPt t ht w v).2.2)
  obtain ⟨_, hLiftRead, hLiftOff, hLiftSm, hLiftProj, hLiftNative⟩ := hB663
  have hWeight (h : ℕ → ℝ) (w : Coord) :
      (∑ j ∈ Finset.range (k + 1), h j • coeff j (pairMap p w)) =
        χ w • (∑ j ∈ Finset.range (k + 1), h j • U j w) := by
    simp only [hCRead, cut]
    exact cutoff_sum_commute (χ w) (fun j => U j w) h k
  have hLRead (t : ℝ) (w : Coord) : L t (pairMap p w) = loc t w := by
    change physicalGaussian d t (pairMap p w) •
      (∑ j ∈ Finset.range (k + 1), t ^ j • coeff j (pairMap p w)) = _
    rw [gaussian_readout, hWeight (fun j => t ^ j) w]
    exact smul_comm _ _ _
  have hLDRead (t : ℝ) (w : Coord) : LD t (pairMap p w) = dot t w := by
    unfold LD poly
    rw [gaussian_readout, hWeight (fun j => t ^ j) w,
      hWeight (fun j => (j : ℝ) * t ^ (j - 1)) w]
    have hs : sqPhase p d w / t ^ 2 = d (pairMap p w) ^ 2 / (4 * t ^ 2) := by
      unfold sqPhase
      rw [div_div]
    rw [← hs]
    unfold dot series
    rw [smul_comm ((-2) / t + sqPhase p d w / t ^ 2) (χ w), ← smul_add, smul_comm]
  have hExtL (t : ℝ) (q : X × X) : L t q = liftField p read (loc t) q := by
    by_cases hq : q ∈ pairDomain p
    · rw [liftField_inside p read (loc t) hq]
      conv_lhs => rw [← hc.writePair q hq]
      exact hLRead t (pairRead read q)
    · have hz (j : ℕ) : coeff j q = 0 := liftField_outside p read (cut j) hq
      simp [L, poly, hz, liftField_outside p read (loc t) hq]
  have hExtLD (t : ℝ) (q : X × X) : LD t q = liftField p read (dot t) q := by
    by_cases hq : q ∈ pairDomain p
    · rw [liftField_inside p read (dot t) hq]
      conv_lhs => rw [← hc.writePair q hq]
      exact hLDRead t (pairRead read q)
    · have hz (j : ℕ) : coeff j q = 0 := liftField_outside p read (cut j) hq
      simp [LD, poly, hz, liftField_outside p read (dot t) hq]
  have hExtLfun : L = fun t => liftField p read (loc t) := by
    funext t q
    exact hExtL t q
  have hExtLDfun : LD = fun t => liftField p read (dot t) := by
    funext t q
    exact hExtLD t q
  have hResRead (t : ℝ) (ht : 0 < t) (w : Coord) (v : F) :
      L t (pairMap p w) = loc t w ∧ Rglob t (pairMap p w) = Rloc t w ∧
      LD t (pairMap p w) v +
        Dp (Dp (fun x : E4 => loc t (x,w.2) v)) w.1 = Rloc t w v := by
    refine ⟨hLRead t w, liftField_readout hc (Rloc t) w, ?_⟩
    rw [hLDRead]
    exact (hLocalPt t ht w v).2.2.2
  have hGlobalSmooth (t : ℝ) (ht : 0 < t) (v : F) :
      ContMDiff PairModel 𝓘(ℝ, F) ∞ (fun q => L t q v) ∧
      ∀ y : X, ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, F) ∞ (fun x => L t (x,y) v) := by
    rw [hExtLfun]
    exact ⟨(hLiftSm t ht v).1, fun y => ((hLiftSm t ht v).2 y).1⟩
  let T := {z : ℝ × (X × X) | 0 < z.1}
  have htcont : Continuous (Prod.fst : ℝ × (X × X) → ℝ) := continuous_fst
  have htne : ∀ z ∈ T, z.1 ≠ 0 := fun _ hz => ne_of_gt hz
  have hccont (j : ℕ) : Continuous (fun z : ℝ × (X × X) => coeff j z.2) :=
    (hCGlobal j).continuous.comp continuous_snd
  have hContSum (wgt : ℕ → ℝ → ℝ) (hwgt : ∀ j, Continuous (wgt j)) :
      Continuous (fun z : ℝ × (X × X) =>
        ∑ j ∈ Finset.range (k + 1), wgt j z.1 • coeff j z.2) :=
    continuous_finsetSum _ fun j _ => ((hwgt j).comp htcont).smul (hccont j)
  have hPolyCont : Continuous (fun z : ℝ × (X × X) => poly z.1 z.2) :=
    hContSum (fun j t => t ^ j) (fun j => continuous_id.pow j)
  have hWeightedCont : Continuous (fun z : ℝ × (X × X) =>
      ∑ j ∈ Finset.range (k + 1), ((j : ℝ) * z.1 ^ (j - 1)) • coeff j z.2) :=
    hContSum (fun j t => (j : ℝ) * t ^ (j - 1))
      (fun j => continuous_const.mul (continuous_id.pow (j - 1)))
  have hDen (z : ℝ × (X × X)) (hz : z ∈ T) : (4 : ℝ) * z.1 ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (htne z hz))
  have hFactor : ContinuousOn (fun z : ℝ × (X × X) =>
      (-2 : ℝ) / z.1 + d z.2 ^ 2 / (4 * z.1 ^ 2)) T :=
    (continuous_const.continuousOn.div htcont.continuousOn htne).add
      (((hd.comp continuous_snd).pow 2).continuousOn.div
        (continuous_const.mul (htcont.pow 2)).continuousOn hDen)
  have hJcont (J : ℝ → X × X → @Mat F _ _) (hJ : J = L ∨ J = LD ∨ J = Rglob) :
      ContinuousOn (fun z : ℝ × (X × X) => J z.1 z.2) T := by
    rcases hJ with rfl | rfl | rfl
    · exact (physicalGaussian_continuous d hd).smul hPolyCont.continuousOn
    · exact (physicalGaussian_continuous d hd).smul
        ((hFactor.smul hPolyCont.continuousOn).add hWeightedCont.continuousOn)
    · exact liftField_time_continuous hc hK hRCont.continuousOn
        (fun t ht w hw => (hZero t ht w hw).2.2)
  have hAll (t : ℝ) (ht : 0 < t) (q : X × X) (v : F) :
      P q.1 (L t q v) = L t q v ∧ L t q (P q.2 v) = L t q v ∧
      (q ∉ KG ∨ a < d q → L t q = 0 ∧ LD t q = 0 ∧ Rglob t q = 0) ∧
      HasDerivAt (fun s : ℝ => L s q v) (LD t q v) t ∧
      LD t q v + Dnat (Dnat (fun x : X => L t (x,q.2) v)) q.1 = Rglob t q v := by
    rw [hExtLfun, hExtLDfun]
    have hProj := hLiftProj t ht q v
    refine ⟨hProj.1, hProj.2, ?_, hLiftNative t ht q v⟩
    intro h
    refine hLiftOff t ht q (h.elim id ?_)
    intro hlt hq
    obtain ⟨w, hw, rfl⟩ := hq
    exact (not_lt_of_ge (hAngle w hw)) hlt
  have hB (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) (q : X × X) (v : F) :
      ‖L t q v‖ ≤ C * physicalGaussian d t q * ‖v‖ ∧
      ‖L t q v - physicalGaussian d t q • coeff 0 q v‖ ≤
        C * t * physicalGaussian d t q * ‖v‖ ∧
      ‖Rglob t q v‖ ≤ C * (physicalGaussian d t q * t ^ k +
        (t ^ 3)⁻¹ * Real.exp (-(a ^ 2 / 16) / t)) * ‖v‖ := by
    by_cases hq : q ∈ pairDomain p
    · let w := pairRead read q
      have hqw : pairMap p w = q := hc.writePair q hq
      rw [← hqw, hLRead, hCRead, gaussian_readout]
      rw [show Rglob t (pairMap p w) = Rloc t w from liftField_readout hc (Rloc t) w]
      exact hBound t ht ht₁ w v
    · have hz (j : ℕ) : coeff j q = 0 := liftField_outside p read (cut j) hq
      have hLZero : L t q = 0 := hExtL t q |>.trans (liftField_outside p read (loc t) hq)
      have hRZero : Rglob t q = 0 := liftField_outside p read (Rloc t) hq
      rw [hLZero, hRZero, hz]
      simp only [zero_apply, smul_zero, sub_zero, norm_zero]
      have hg : 0 ≤ physicalGaussian d t q := by
        unfold physicalGaussian
        positivity
      exact ⟨by positivity, by positivity, by positivity⟩
  exact ⟨Rloc, hResRead, hGlobalSmooth, hJcont, hAll, C, hC, hB⟩

end PatchAssembly

private abbrev Sphere := S4StereographicMetric.S4
private abbrev CoordPair := E4 × E4
private abbrev SpherePair := Sphere × Sphere

private def branchChart (c : Bool) : OpenPartialHomeomorph Sphere E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH

private theorem branchTarget (c : Bool) : (branchChart c).target = univ := by
  cases c
  · exact RoundS4CyclicGeometry.chartZero_target
  · exact RoundS4CyclicGeometry.chartInfinity_target

private theorem actualZeroChart (x : E4) :
    sphereMap false x = RoundS4CyclicGeometry.chartZero x := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    change (2 * x j) / (1 + ‖x‖ ^ 2) = (RoundS4CyclicGeometry.chartZeroAmbient x).ofLp j.succ
    fin_cases j <;> rfl

private theorem actualInfinityChart (x : E4) :
    sphereMap true x = RoundS4CyclicGeometry.chartInfinity x := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    change (2 * S4StereographicMetric.reflection x j) / (1 + ‖x‖ ^ 2) =
      (RoundS4CyclicGeometry.chartInfinityAmbient x).ofLp j.succ
    fin_cases j <;>
      simp [S4StereographicMetric.reflection, RoundS4CyclicGeometry.chartInfinityAmbient] <;>
      ring

private theorem branchInverse (c : Bool) (x : E4) :
    (branchChart c).symm x = sphereMap c x := by
  cases c
  · exact (RoundS4CyclicGeometry.chartZeroOPH_inverse_literal x).trans (actualZeroChart x).symm
  · exact (RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal x).trans
      (actualInfinityChart x).symm

private theorem branchSource (c : Bool) : (branchChart c).source = range (sphereMap c) := by
  ext p
  constructor
  · intro hp
    refine ⟨branchChart c p, ?_⟩
    rw [← branchInverse c]
    exact (branchChart c).left_inv hp
  · rintro ⟨x, rfl⟩
    rw [← branchInverse c]
    exact (branchChart c).map_target (by rw [branchTarget]; exact mem_univ _)

private def patchRead (c : Bool) (q : Sphere) : E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH q else RoundS4CyclicGeometry.chartZeroOPH q

private theorem patchRead_eq (c : Bool) (q : Sphere) :
    patchRead c q = branchChart c q := by
  cases c <;> rfl

private theorem patchRead_apply (c : Bool) (x : E4) : patchRead c (sphereMap c x) = x := by
  rw [patchRead_eq, ← branchInverse c]
  exact (branchChart c).right_inv (by rw [branchTarget]; exact mem_univ _)

private theorem sphereMap_patchRead {c : Bool} {q : Sphere} (hq : q ∈ range (sphereMap c)) :
    sphereMap c (patchRead c q) = q := by
  obtain ⟨x, rfl⟩ := hq
  rw [patchRead_apply]

private theorem patchRead_smooth (c : Bool) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ (patchRead c) (range (sphereMap c)) := by
  rw [← branchSource c]
  cases c
  · exact RoundS4CyclicGeometry.chartZeroOPH_smooth
  · exact RoundS4CyclicGeometry.chartInfinityOPH_smooth

private def patchToSphere (c : Bool) (w : CoordPair) : SpherePair :=
  (sphereMap c w.1, sphereMap c w.2)

private def patchDomain (c : Bool) : Set SpherePair :=
  range (sphereMap c) ×ˢ range (sphereMap c)

private theorem patchDomain_open (c : Bool) : IsOpen (patchDomain c) := by
  unfold patchDomain
  rw [← branchSource c]
  exact (branchChart c).open_source.prod (branchChart c).open_source

private theorem patchToSphere_continuous (c : Bool) : Continuous (patchToSphere c) :=
  ((sphereMap_smooth c ∞).continuous.comp continuous_fst).prodMk
    ((sphereMap_smooth c ∞).continuous.comp continuous_snd)

private theorem patchRead_pair_smooth (c : Bool) :
    ContMDiffOn ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, CoordPair) ∞
      (fun q : SpherePair => (patchRead c q.1, patchRead c q.2)) (patchDomain c) :=
  ((patchRead_smooth c).comp contMDiff_fst.contMDiffOn (fun _ h => h.1)).prodMk_space
    ((patchRead_smooth c).comp contMDiff_snd.contMDiffOn (fun _ h => h.2))



private theorem actualChartLaws (c : Bool) : ChartLaws (sphereMap c) (patchRead c) := by
  refine ⟨patchToSphere_continuous c, patchDomain_open c, patchRead_pair_smooth c, ?_, ?_⟩
  · intro w
    exact Prod.ext (patchRead_apply c w.1) (patchRead_apply c w.2)
  · intro q hq
    exact Prod.ext (sphereMap_patchRead hq.1) (sphereMap_patchRead hq.2)

private theorem originalAngle_continuous :
    Continuous (fun q : Sphere × Sphere => InnerProductGeometry.angle (q.2 : E5) (q.1 : E5)) := by
  have hUnit (q : Sphere) : ‖(q : E5)‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp q.property
  have hne (q : Sphere) : (q : E5) ≠ 0 := by
    intro hq
    have h := hUnit q
    rw [hq, norm_zero] at h
    exact zero_ne_one h
  let f : Sphere × Sphere → E5 × E5 := fun q => ((q.2 : E5), (q.1 : E5))
  have hf : Continuous f :=
    (continuous_subtype_val.comp continuous_snd).prodMk (continuous_subtype_val.comp continuous_fst)
  rw [continuous_iff_continuousAt]
  intro q
  have hAngle := InnerProductGeometry.continuousAt_angle (x := f q) (hne q.2) (hne q.1)
  exact ContinuousAt.comp_of_eq (f := f) hAngle hf.continuousAt rfl

run_cmd recordBoundary "COORDINATE_ASSEMBLY_AND_ACTUAL_BOTH_CHARTS_COMPLETE"

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5200000 in
set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem the_same_native_normal_cutoff_extends_to_the_actual_global_physical_heat_patch :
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
    ∀ (a b : S4) (c : Bool),
    let Uplus := S4LocalTwistedCharts.plusBase E a b
    let Uminus := S4LocalTwistedCharts.minusBase E a b
    let p := sphereMap c
    let O := p ⁻¹' (Uplus ∩ Uminus)
    let B := Fin 2 × Fin 2
    let C := EuclideanSpace ℂ B
    let CM := C →L[ℂ] C
    let Pair := WithLp 2 (C × C)
    let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (S4StereographicMetric.basis i)
    let gInv := fun x : E4 => (conformalFactor x ^ 2)⁻¹
    let cp := fun (j : B) (q : S4) =>
      ((S4LocalTwistedCharts.plusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q)
    let cm := fun (j : B) (q : S4) =>
      ((S4LocalTwistedCharts.minusChart a).symmL ℂ q (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 q)
    let coordP := fun (q : S4) (z : TwistedPlus E q) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cp j q) z) : C)
    let coordM := fun (q : S4) (z : TwistedMinus E q) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cm j q) z) : C)
    let DP := S4TwistedCovariantDerivative.tensorConnectionPlus E A
    let DM := S4TwistedCovariantDerivative.tensorConnectionMinus E A
    let γP := fun (i : Fin 4) (j : B) (x : E4) =>
      coordP (p x) (DP (cp j) (p x) (Y i x))
    let γM := fun (i : Fin 4) (j : B) (x : E4) =>
      coordM (p x) (DM (cm j) (p x) (Y i x))
    let invP := fun (q : S4) (v : C) => ∑ j : B, v j • cp j q
    let invM := fun (q : S4) (v : C) => ∑ j : B, v j • cm j q
    ∀ (Ac : Bool → Fin 4 → E4 → CM) (Bc : Bool → E4 → CM),
      (∀ s i, ContDiffOn ℝ ∞ (Ac s i) O) → (∀ s, ContDiffOn ℝ ∞ (Bc s) O) →
      (∀ (i : Fin 4) (x : E4) (v : C),
        Ac false i x v = (∑ j : B, v j • coordM (p x)
          (twistedCliffordPlus E (p x) (gInv x • Y i x) (cp j (p x)))) ∧
        Ac true i x v = (∑ j : B, v j • coordP (p x)
          (twistedCliffordMinus E (p x) (gInv x • Y i x) (cm j (p x))))) →
      (∀ (x : E4) (v : C),
        Bc false x v = (∑ i : Fin 4, Ac false i x (∑ j : B, v j • γP i j x)) ∧
        Bc true x v = (∑ i : Fin 4, Ac true i x (∑ j : B, v j • γM i j x))) →
      ∀ (G : E4 → Pair →L[ℂ] Famb) (H : E4 → Famb →L[ℂ] Pair),
      ContDiffOn ℝ ∞ G O → ContDiffOn ℝ ∞ H O →
      (∀ x ∈ O, ∀ u : Pair, H x (G x u) = u) →
      (∀ x ∈ O, (G x).comp (H x) = P (p x)) →
      (∀ x ∈ O, ∀ z w : C, G x (WithLp.toLp 2 (z,w)) =
        XiAmb (WithLp.toLp 2 (IP (p x) (invP (p x) z), IM (p x) (invM (p x) w)))) →
      (∀ x ∈ O, ∀ z w : Camb, H x (XiAmb (WithLp.toLp 2 (z,w))) =
        WithLp.toLp 2 (coordP (p x) (JP (p x) z), coordM (p x) (JM (p x) w))) →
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
      let gauss := fun (t : ℝ) (w : Z) =>
        ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(φ w) / t)
      let readP := fun (f : S4 → Famb) (q : S4) => JP q (WithLp.ofLp (XiAmb.symm (f q))).1
      let readM := fun (f : S4 → Famb) (q : S4) => JM q (WithLp.ofLp (XiAmb.symm (f q))).2
      let Dnat := fun (f : S4 → Famb) (q : S4) =>
        XiAmb (WithLp.toLp 2
          (IP q (S4TwistedDirac.diracMinus E A (readM f) q),
           IM q (S4TwistedDirac.diracPlus E A (readP f) q)))
      let I := (𝓡 4).prod (𝓡 4)
      let toSphere := fun (w : Z) => (p w.1, p w.2)
      let d := fun (q : S4 × S4) => InnerProductGeometry.angle (q.2 : E5) (q.1 : E5)
      let gphys := fun (t : ℝ) (q : S4 × S4) =>
        ((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(d q ^ 2) / (4 * t))
      ∀ y₀ ∈ O,
        ∃ (r R : ℝ) (N : Z → S4),
          0 < r ∧ r < Real.pi / 2 ∧ 0 < R ∧
          (∀ z : Z, (N z : E5) = normalValue z) ∧
          let Ba := Metric.ball (0 : E4) r
          let Y := Metric.ball y₀ R
          let Ω := Ba ×ˢ Y
          let F := fun z : Z => physicalRead (N z)
          let S := fun z : Z => (F z, z.2)
          let V := S '' Ω
          IsOpen V ∧ ContDiffOn ℝ ∞ F Ω ∧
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
            (∀ (k : ℕ) (t : ℝ), 0 < t → ∀ w ∈ V, ∀ v : Famb,
              let series := fun (s : ℝ) (w' : Z) =>
                ∑ j ∈ Finset.range (k + 1), (s ^ j) • kernel (U j) w' v
              let dt := (gauss t w) •
                (((-2) / t + φ w / t ^ 2) • series t w +
                  ∑ j ∈ Finset.range (k + 1), ((j : ℝ) * t ^ (j - 1)) • kernel (U j) w v)
              let heat := fun (s : ℝ) (w' : Z) => gauss s w' • series s w'
              let slice := fun x : E4 => heat t (x, w.2)
              HasDerivAt (fun s : ℝ => heat s w) dt t ∧
              dt + Dp (Dp slice) w.1 = (gauss t w * t ^ k) • kernel (Pnorm (U k)) w v) ∧
             IsOpen O ∧ V ⊆ O ×ˢ O ∧ ContDiffOn ℝ ∞ φ V ∧
             let Finish := fun (K : Set Z) (a : ℝ) (χ : Z → ℝ) =>
               let M := Famb →L[ℂ] Famb
               let Kglob := toSphere '' K
               let lift (f : Z → M) (q : S4 × S4) : M := by
                 classical
                 exact if q.1 ∈ Set.range p ∧ q.2 ∈ Set.range p then
                   f (physicalRead q.1, physicalRead q.2) else 0
               let coeff (j : ℕ) : S4 × S4 → M := lift (fun w => χ w • kernel (U j) w)
               IsCompact Kglob ∧
               (∀ j v, ContMDiff I 𝓘(ℝ, Famb) ∞ (fun q : S4 × S4 => coeff j q v)) ∧
               (∀ (j : ℕ) (w : Z), coeff j (toSphere w) = χ w • kernel (U j) w) ∧
               (∀ (j : ℕ) (q : S4 × S4), q ∉ Kglob → coeff j q = 0) ∧
               (∀ y ∈ Y, χ (y,y) = 1 → coeff 0 (p y,p y) = P (p y)) ∧
               ∀ k : ℕ,
               let poly := fun (t : ℝ) (q : S4 × S4) =>
                 ∑ j ∈ Finset.range (k+1), (t ^ j) • coeff j q
               let L := fun (t : ℝ) (q : S4 × S4) => gphys t q • poly t q
               let LD := fun (t : ℝ) (q : S4 × S4) => gphys t q •
                 (((-2) / t + d q ^ 2 / (4 * t ^ 2)) • poly t q +
                   ∑ j ∈ Finset.range (k+1), ((j : ℝ) * t ^ (j-1)) • coeff j q)
               ∃ Rloc : ℝ → Z → M,
               let Rglob := fun t : ℝ => lift (Rloc t)
               (∀ (t : ℝ), 0 < t → ∀ (w : Z) (v : Famb),
                 let loc := fun (s : ℝ) (w' : Z) =>
                   χ w' • (gauss s w' • (∑ j ∈ Finset.range (k+1), (s ^ j) • kernel (U j) w'))
                 L t (toSphere w) = loc t w ∧
                 Rglob t (toSphere w) = Rloc t w ∧
                 LD t (toSphere w) v + Dp (Dp (fun x : E4 => loc t (x,w.2) v)) w.1 = Rloc t w v) ∧
               (∀ (t : ℝ), 0 < t → ∀ v : Famb,
                 ContMDiff I 𝓘(ℝ, Famb) ∞ (fun q : S4 × S4 => L t q v) ∧
                 ∀ y : S4, ContMDiff (𝓡 4) 𝓘(ℝ, Famb) ∞ (fun x : S4 => L t (x,y) v)) ∧
               (∀ (J : ℝ → S4 × S4 → M), J = L ∨ J = LD ∨ J = Rglob →
                 ContinuousOn (fun z : ℝ × (S4 × S4) => J z.1 z.2)
                   {z : ℝ × (S4 × S4) | 0 < z.1}) ∧
               (∀ (t : ℝ), 0 < t → ∀ (q : S4 × S4) (v : Famb),
                 P q.1 (L t q v) = L t q v ∧ L t q (P q.2 v) = L t q v ∧
                 (q ∉ Kglob ∨ a < d q → L t q = 0 ∧ LD t q = 0 ∧ Rglob t q = 0) ∧
                 HasDerivAt (fun s : ℝ => L s q v) (LD t q v) t ∧
                 LD t q v + Dnat (Dnat (fun x : S4 => L t (x,q.2) v)) q.1 = Rglob t q v) ∧
               ∃ B₀ : ℝ, 0 ≤ B₀ ∧
                 ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ (q : S4 × S4) (v : Famb),
                   ‖L t q v‖ ≤ B₀ * gphys t q * ‖v‖ ∧
                   ‖L t q v - gphys t q • coeff 0 q v‖ ≤ B₀ * t * gphys t q * ‖v‖ ∧
                   ‖Rglob t q v‖ ≤ B₀ * (gphys t q * t ^ k +
                     (t ^ 3)⁻¹ * Real.exp (-(a ^ 2 / 16) / t)) * ‖v‖
             (∀ (a : ℝ), 0 < a →
               ∀ (K Bnd : Set Z), IsCompact K → K ⊆ V → Bnd ⊆ K →
               (∀ w ∈ K, d (toSphere w) ≤ a) → (∀ w ∈ Bnd, a ^ 2 / 16 ≤ φ w) →
               ∀ (χ : Z → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ K →
                 (∀ w, 0 ≤ χ w ∧ χ w ≤ 1) →
                 (∀ w : Z, w ∉ Bnd →
                   (fun x : E4 => χ (x,w.2)) =ᶠ[𝓝 w.1] (fun _ => χ w)) →
                 Finish K a χ) ∧
             ∀ (a : ℝ), 0 < a → a < r →
               let ε := a ^ 2 / 16
               let K := S '' (Metric.closedBall (0 : E4) a ×ˢ Metric.closedBall y₀ (R / 2))
               ∃ (cy : ContDiffBump y₀) (cx : ContDiffBump (0 : ℝ)),
                 cy.rIn = R/4 ∧ cy.rOut = R/2 ∧ cx.rIn = ε ∧ cx.rOut = a ^ 2 / 4 ∧
                 let χ : Z → ℝ := fun w => by
                   classical
                   exact if w ∈ V then cy w.2 * cx (φ w) else 0
                 (∀ y ∈ Metric.ball y₀ (R/4), (y,y) ∈ K ∧ χ (y,y) = 1) ∧ Finish K a χ := by
  intro S4 E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hMetric VP VM n Camb Famb IP IM JP JM XiAmb P
    hJP hJM hP hIPSm hIMSm hJPSm hJMSm a₀ b c Uplus Uminus p O B C CM Pair Yvec gInv
    cp cm coordP coordM DP DM γP γM invP invM
    Ac Bc hAc hBc hAcValue hBcValue G H hG hH hHG hGH hGValue hHValue
    act Dloc Dp F₈ M₈ idx Xi XiL XiI Z normRead normalValue physicalRead J aVol δ φ gauss
    readP readM Dnat I toSphere d gphys y₀ hy₀
  let common := @S4ActualPhysicalGaussianCutoffPatch.actual_native_radial_heat_family_produces_the_same_cutoff_patch_and_residual.{u}
    E A hA hC hMetric n IP IM JP JM XiAmb P hJP hJM hP hIPSm hIMSm hJPSm hJMSm
    a₀ b c Ac Bc hAc hBc hAcValue hBcValue G H hG hH hHG hGH hGValue hHValue y₀ hy₀
  run_tac do liftM (recordBoundary "SAME_ACTUAL_B671_APPLICATION")
  obtain ⟨r, R, N, hr, hrpi, hR, hN, hOpen, hF, hVShape, hGeometry, hDiagonal,
    Linv, Γ, Pnorm, Rpar, U, hLinv, hLeft, hRight, hΓSm, hΓSkew, hΓ,
    hPnorm, hRpar, hRparUnitary, hRparDiag, hU, hUZero, hUSucc, hTZero, hTSucc,
    hKernels, hKDiag, hKProj, hKSquare, hRawHeat, hO, hVO, hφ, hCut⟩ := common
  refine ⟨r, R, N, hr, hrpi, hR, hN, ?_⟩
  intro Ba Y Ω F S V
  refine ⟨hOpen, hF, hVShape, hGeometry, hDiagonal, Linv, Γ, Pnorm, Rpar, U,
    hLinv, hLeft, hRight, hΓSm, hΓSkew, hΓ, hPnorm, hRpar, hRparUnitary,
    hRparDiag, hU, hUZero, hUSucc, ?_⟩
  intro T
  refine ⟨hTZero, hTSucc, ?_⟩
  intro kernel
  refine ⟨hKernels, hKDiag, hKProj, hKSquare, hRawHeat, hO, hVO, hφ, ?_⟩
  intro Finish
  run_tac do liftM (recordBoundary "ORIGINAL_GEOMETRY_RECURSION_AND_UNCUT_READBACKS")
  have hB663 : squareLift p physicalRead O P Dp Dnat :=
    @S4LiftPhysicalHeatPatch.actual_compactly_supported_physical_heat_patch_has_the_same_global_native_residual.{u}
      E A hA hC hMetric n IP IM JP JM XiAmb P hJP hJM hP hIPSm hIMSm hJPSm hJMSm
      a₀ b c Ac Bc hAc hBc hAcValue hBcValue G H hG hH hHG hGH hGValue hHValue
  have hChart : ChartLaws p physicalRead := actualChartLaws c
  have hd : Continuous d := originalAngle_continuous
  run_tac do liftM (recordBoundary "SAME_B663_SQUARE_AND_LITERAL_INVERSE")
  let symbol : (E4 → ℝ) → E4 → Famb → Famb := fun b x v =>
    let u := WithLp.ofLp (H x v)
    G x (WithLp.toLp 2
      (∑ i : Fin 4, fderiv ℝ b x (S4StereographicMetric.basis i) • Ac true i x u.2,
       ∑ i : Fin 4, fderiv ℝ b x (S4StereographicMetric.basis i) • Ac false i x u.1))
  run_tac do liftM (recordBoundary "BEFORE_EXACT_B671_CUTOFF_TAIL_TRANSPORT")
  have hCutTyped : originalCutoffTail p d P Dp Y V (fun j => kernel (U j))
      (fun j => kernel (Pnorm (U j))) symbol := hCut
  run_tac do liftM (recordBoundary "EXACT_B671_CUTOFF_TAIL_TRANSPORTED")
  have hFinish : ∀ (a : ℝ), 0 < a →
      ∀ (K Bnd : Set Z), IsCompact K → K ⊆ V → Bnd ⊆ K →
      (∀ w ∈ K, d (toSphere w) ≤ a) → (∀ w ∈ Bnd, a ^ 2 / 16 ≤ φ w) →
      ∀ (χ : Z → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ K →
        (∀ w, 0 ≤ χ w ∧ χ w ≤ 1) →
        (∀ w : Z, w ∉ Bnd →
          (fun x : E4 => χ (x,w.2)) =ᶠ[𝓝 w.1] (fun _ => χ w)) →
        Finish K a χ := by
    intro a ha K Bnd hK hKV hBK hAngle hAnnulus χ hχ hSupp hOne hConst
    have hLoc := use_original_cutoff p d P Dp Y V (fun j => kernel (U j))
      (fun j => kernel (Pnorm (U j))) symbol hCutTyped a ha K Bnd hK hKV hBK
      hAnnulus χ hχ hSupp hOne hConst
    exact finish_assembly p physicalRead d hd hChart O P Dp Dnat Y
      (fun j => kernel (U j)) K a χ hK (hKV.trans hVO) hAngle hSupp hB663 hLoc
  run_tac do liftM (recordBoundary "UNIVERSAL_ACTUAL_CUTOFF_FINISH")
  refine ⟨hFinish, ?_⟩
  intro a ha har ε K
  have hS : ContDiffOn ℝ ∞ S Ω := hF.prodMk contDiff_snd.contDiffOn
  have hPhase : ∀ z ∈ Ω, (S z).2 = z.2 ∧ φ (S z) = ‖z.1‖ ^ 2 / 4 :=
    fun z hz => ⟨rfl, (hGeometry z hz).2.2.2⟩
  obtain ⟨cy, cx, hcyIn, hcyOut, hcxIn, hcxOut, hK, hKV, hBK, _, _, hAngle,
    hAnnulus, hχ, hSupp, hOne, hConst, hInner⟩ :=
    S4OriginalAngularCutoffInNativeNormalChart.the_same_native_normal_chart_has_a_compact_smooth_cutoff_with_exact_angular_annulus
      c y₀ r R hr hR S V rfl hOpen hS hφ hPhase hDiagonal a ha har
  refine ⟨cy, cx, hcyIn, hcyOut, hcxIn, hcxOut, ?_⟩
  intro χ
  let Bnd : Set Z := {w ∈ K | ε ≤ φ w}
  run_tac do liftM (recordBoundary "B684_ACTUAL_ARBITRARY_ANGULAR_RADIUS_AND_INNER_DIAGONAL")
  exact ⟨hInner, hFinish a ha K Bnd hK hKV hBK hAngle hAnnulus χ hχ hSupp hOne hConst⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualLiftOfTheSameNativeHeatCutoff

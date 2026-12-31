import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSmooth
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import KnotHolonomy.ProofExecution20261113.S4NativeJetContinuousCoordinates
import KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

noncomputable section

open Set Filter Function Bundle Manifold Module MeasureTheory
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113.S4TwistedClifford
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open KnotHolonomy.ProofExecution20261113.S4NativeMeasuredJetQuotient
open scoped _root_.Topology Manifold ContDiff MeasureTheory ENNReal BigOperators Bundle
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4NativeWeightedRawSobolevPair

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B277:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b2285e2e5588_B277_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B277" then
    IO.FS.withFile "B277_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Sphere4 := S4StereographicMetric.S4
private abbrev T (p : Sphere4) := TangentSpace (𝓡 4) p
private abbrev Coord (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev Blocks (n : ℕ) := PiLp 2 (fun _ : Fin 5 => Coord n)
private abbrev JetModel := E4 →L[ℝ] TensorModel
private abbrev Jet (V : Sphere4 → Type u)
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)] :=
  fun p : Sphere4 => T p →L[ℝ] V p
private abbrev X (p : Sphere4) (i : Fin 5) :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))
private abbrev μ := S4RoundVolume.roundVolume

private theorem continuous_projected_mvfderiv
    (ψ : Sphere4 → ℝ) (hψ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ) (i : Fin 5) :
    Continuous (fun p : Sphere4 => mvfderiv (𝓡 4) ψ p (X p i)) := by
  have hField : Continuous (fun p : Sphere4 => Bundle.TotalSpace.mk' E4 p (X p i)) :=
    (S4TwistedDiracSmooth.projected_constant_field_smooth
      (EuclideanSpace.single i (1 : ℝ))).continuous
  have hMap : ContMDiff (𝓡 4).tangent (𝓘(ℝ, ℝ)).tangent ∞
      (tangentMap (𝓡 4) 𝓘(ℝ, ℝ) ψ) :=
    hψ.contMDiff_tangentMap (by simp)
  have hSnd : ContMDiff (𝓘(ℝ, ℝ)).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle 𝓘(ℝ, ℝ) ℝ => q.snd) :=
    contMDiff_snd_tangentBundle_modelSpace _ _
  have hComp := hSnd.continuous.comp (hMap.continuous.comp hField)
  change Continuous (fun p : Sphere4 =>
    (tangentMap (𝓡 4) 𝓘(ℝ, ℝ) ψ (Bundle.TotalSpace.mk' E4 p (X p i))).snd) at hComp
  exact hComp

private theorem weighted_memLp {n : ℕ} (a : Sphere4 → ℝ) (ha : Continuous a)
    {f : Sphere4 → Coord n} (hf : MemLp f 2 μ) :
    MemLp (fun p : Sphere4 => a p • f p) 2 μ := by
  obtain ⟨b, hb⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_univ : IsCompact (univ : Set Sphere4)) ha.continuousOn
  refine hf.of_le_mul (c := b) (ha.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p => ?_)
  calc
    ‖a p • f p‖ ≤ ‖a p‖ * ‖f p‖ := norm_smul_le _ _
    _ ≤ b * ‖f p‖ := mul_le_mul_of_nonneg_right (hb p (mem_univ p)) (norm_nonneg _)

run_cmd recordBoundary "ACTUAL_PROJECTED_DIFFERENTIAL_AND_COMPACT_MULTIPLIERS_END"

section BundleCoordinates

variable {V : Sphere4 → Type u}
variable [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
variable [∀ p, NormedSpace ℝ (V p)] [∀ p, IsScalarTower ℝ ℂ (V p)]
variable [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
variable [FiberBundle TensorModel V] [VectorBundle ℝ TensorModel V]

private theorem isometry_real_smul {n : ℕ}
    (I : (p : Sphere4) → V p →ₗᵢ[ℂ] Coord n) (p : Sphere4) (a : ℝ) (z : V p) :
    I p (a • z) = a • I p z := by
  calc
    I p (a • z) = I p ((a : ℂ) • z) :=
      congrArg (I p) (RCLike.real_smul_eq_coe_smul (K := ℂ) a z)
    _ = (a : ℂ) • I p z := (I p).toLinearMap.map_smul _ _
    _ = a • I p z := (RCLike.real_smul_eq_coe_smul (K := ℂ) a (I p z)).symm

private theorem section_encode_memLp {n : ℕ}
    (I : (p : Sphere4) → V p →ₗᵢ[ℂ] Coord n)
    (hI : Continuous (fun q : Bundle.TotalSpace TensorModel V => I q.proj q.snd))
    (s : RoundL2Raw V) : MemLp (fun p => I p (s.1 p)) 2 μ := by
  letI : MeasurableSpace (Bundle.TotalSpace TensorModel V) := borel _
  letI : BorelSpace (Bundle.TotalSpace TensorModel V) := ⟨rfl⟩
  have hBundle : AEMeasurable
      (fun p : Sphere4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) μ := s.2.1
  have hMeas : AEMeasurable (fun p : Sphere4 => I p (s.1 p)) μ :=
    hI.measurable.comp_aemeasurable' hBundle
  apply (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).2
  simpa only [LinearIsometry.norm_map] using s.2.2

private theorem section_raw_from_coordinates {n : ℕ}
    (I : (p : Sphere4) → V p →ₗᵢ[ℂ] Coord n)
    (J : (p : Sphere4) → Coord n →ₗ[ℂ] V p)
    (hJI : ∀ p (z : V p), J p (I p z) = z)
    (hJ : Continuous (fun y : Sphere4 × Coord n => Bundle.TotalSpace.mk' TensorModel y.1
      (J y.1 y.2)))
    (s : (p : Sphere4) → V p) (hs : MemLp (fun p => I p (s p)) 2 μ) :
    ∃ r : RoundL2Raw V, ∀ p, r.1 p = s p := by
  refine ⟨⟨s, ?_, ?_⟩, fun _ => rfl⟩
  · letI : MeasurableSpace (Bundle.TotalSpace TensorModel V) := borel _
    letI : BorelSpace (Bundle.TotalSpace TensorModel V) := ⟨rfl⟩
    have hp : AEMeasurable (fun p : Sphere4 => (p, I p (s p))) μ :=
      measurable_id.aemeasurable.prodMk hs.aestronglyMeasurable.aemeasurable
    simpa only [Function.comp_def, hJI] using hJ.measurable.comp_aemeasurable' hp
  · have hn := (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).1 hs
    simpa only [LinearIsometry.norm_map] using hn

run_cmd recordBoundary "ACTUAL_ROUND_RAW_SECTION_VALUES_AND_ENERGY_END"

private abbrev encode {n : ℕ} (I : (p : Sphere4) → V p →ₗᵢ[ℂ] Coord n)
    (p : Sphere4) (A : Jet V p) : Blocks n :=
  WithLp.toLp 2 (fun i : Fin 5 => I p (A (X p i)))

private theorem encode_norm_square {n : ℕ} (I : (p : Sphere4) → V p →ₗᵢ[ℂ] Coord n)
    (p : Sphere4) (A : Jet V p) :
    ‖encode I p A‖ ^ 2 = ∑ i : Fin 5, ‖A (X p i)‖ ^ 2 := by
  rw [encode, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  change ‖I p (A (X p i))‖ ^ 2 = ‖A (X p i)‖ ^ 2
  rw [(I p).norm_map]

private theorem jet_encode_memLp {n : ℕ}
    (I : (p : Sphere4) → V p →ₗᵢ[ℂ] Coord n)
    (hEnc : Continuous (fun q : Bundle.TotalSpace JetModel (Jet V) => encode I q.proj q.snd))
    (s : RoundJetRaw V TensorModel) : MemLp (fun p => encode I p (s.1 p)) 2 μ := by
  letI : MeasurableSpace (Bundle.TotalSpace JetModel (Jet V)) := borel _
  letI : BorelSpace (Bundle.TotalSpace JetModel (Jet V)) := ⟨rfl⟩
  have hBundle : AEMeasurable
      (fun p : Sphere4 => Bundle.TotalSpace.mk' JetModel (E := Jet V) p (s.1 p)) μ := s.2.1
  have hMeas : AEMeasurable (fun p : Sphere4 => encode I p (s.1 p)) μ :=
    hEnc.measurable.comp_aemeasurable' hBundle
  apply (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).2
  simpa only [encode_norm_square] using s.2.2

private theorem jet_raw_from_coordinates {n : ℕ}
    (I : (p : Sphere4) → V p →ₗᵢ[ℂ] Coord n)
    (J : (p : Sphere4) → Coord n →ₗ[ℂ] V p)
    (D : (p : Sphere4) → (Fin 5 → V p) →ₗ[ℝ] Jet V p)
    (hJI : ∀ p (z : V p), J p (I p z) = z)
    (hDec : Continuous (fun y : Sphere4 × Blocks n => Bundle.TotalSpace.mk' JetModel (E := Jet V)
      y.1 (D y.1 (fun i : Fin 5 => J y.1 (y.2 i)))))
    (hLeft : ∀ p (A : Jet V p), D p (fun i : Fin 5 => A (X p i)) = A)
    (L : (p : Sphere4) → Jet V p) (hL : MemLp (fun p => encode I p (L p)) 2 μ) :
    ∃ l : RoundJetRaw V TensorModel, ∀ p, l.1 p = L p := by
  refine ⟨⟨L, ?_, ?_⟩, fun _ => rfl⟩
  · letI : MeasurableSpace (Bundle.TotalSpace JetModel (Jet V)) := borel _
    letI : BorelSpace (Bundle.TotalSpace JetModel (Jet V)) := ⟨rfl⟩
    have hp : AEMeasurable (fun p : Sphere4 => (p, encode I p (L p))) μ :=
      measurable_id.aemeasurable.prodMk hL.aestronglyMeasurable.aemeasurable
    have hValue (p : Sphere4) : D p (fun i : Fin 5 => J p (encode I p (L p) i)) = L p := by
      have hCoord : (fun i : Fin 5 => J p (encode I p (L p) i)) = fun i => L p (X p i) := by
        funext i
        exact hJI p (L p (X p i))
      rw [hCoord, hLeft]
    simpa only [Function.comp_def, hValue] using hDec.measurable.comp_aemeasurable' hp
  · have hn := (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).1 hL
    simpa only [encode_norm_square] using hn

end BundleCoordinates

private theorem blocks_memLp_of_coordinates {n : ℕ} (F : Sphere4 → Blocks n)
    (hF : ∀ i : Fin 5, MemLp (fun p => F p i) 2 μ) : MemLp F 2 μ := by
  have hPi : AEMeasurable (fun p : Sphere4 => (fun i : Fin 5 => F p i)) μ :=
    AEMeasurable.of_eval fun i => (hF i).aestronglyMeasurable.aemeasurable
  have hCont : Continuous (fun x : Fin 5 → Coord n => (WithLp.toLp 2 x : Blocks n)) :=
    PiLp.continuous_toLp 2 _
  have hMeas : AEMeasurable F μ := by
    have hm := hCont.measurable.comp_aemeasurable' hPi
    change AEMeasurable (fun p : Sphere4 => WithLp.toLp 2 (WithLp.ofLp (F p))) μ at hm
    simpa only [WithLp.toLp_ofLp] using hm
  apply (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).2
  have hEnergy : (fun p : Sphere4 => ‖F p‖ ^ 2) =
      (fun p : Sphere4 => ∑ i : Fin 5, ‖F p i‖ ^ 2) :=
    funext fun p => PiLp.norm_sq_eq_of_L2 (fun _ : Fin 5 => Coord n) (F p)
  rw [hEnergy]
  exact integrable_finsetSum Finset.univ fun i _ =>
    (memLp_two_iff_integrable_sq_norm (hF i).aestronglyMeasurable).1 (hF i)

run_cmd recordBoundary "ACTUAL_NATIVE_JET_BLOCKS_AND_RECONSTRUCTION_END"

theorem exists_affine_weighted_native_raw_sobolev_pair :
  ∀ (V : S4 → Type u)
    [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
    [∀ p, NormedSpace ℝ (V p)] [∀ p, IsScalarTower ℝ ℂ (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
    [FiberBundle TensorModel V] [VectorBundle ℝ TensorModel V]
    (n : ℕ)
    (I : (p : S4) → V p →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (J : (p : S4) → EuclideanSpace ℂ (Fin n) →ₗ[ℂ] V p),
    (∀ (p : S4) (z : V p), J p (I p z) = z) →
    Continuous (fun q : Bundle.TotalSpace TensorModel V => I q.proj q.snd) →
    Continuous (fun y : S4 × EuclideanSpace ℂ (Fin n) =>
      Bundle.TotalSpace.mk' TensorModel y.1 (J y.1 y.2)) →
    ∀ (α ψ : S4 → ℝ), Continuous α → ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ →
    ∀ (s t : RoundL2Raw V) (j k : RoundJetRaw V TensorModel),
      ∃ (r : RoundL2Raw V) (l : RoundJetRaw V TensorModel),
        (∀ p : S4, r.1 p = t.1 p + α p • s.1 p) ∧
        (∀ (p : S4) (v : TangentSpace (𝓡 4) p),
          l.1 p v = k.1 p v + α p • j.1 p v + mvfderiv (𝓡 4) ψ p v • s.1 p) := by
  intro V _ _ _ _ _ _ _ n I J hJI hI hJ α ψ hα hψ s t j k
  let r (p : Sphere4) : V p := t.1 p + α p • s.1 p
  let L (p : Sphere4) : Jet V p :=
    k.1 p + α p • j.1 p + (mvfderiv (𝓡 4) ψ p).smulRight (s.1 p)
  have hs : MemLp (fun p => I p (s.1 p)) 2 μ := section_encode_memLp I hI s
  have ht : MemLp (fun p => I p (t.1 p)) 2 μ := section_encode_memLp I hI t
  have hr : MemLp (fun p => I p (r p)) 2 μ := by
    have hValue : (fun p => I p (r p)) =
        (fun p => I p (t.1 p)) + (fun p => α p • I p (s.1 p)) := by
      funext p
      simp only [r, Pi.add_apply, map_add, isometry_real_smul]
    rw [hValue]
    exact ht.add (weighted_memLp α hα hs)
  obtain ⟨rRaw, hrRaw⟩ := section_raw_from_coordinates I J hJI hJ r hr
  obtain ⟨D, hEnc, hDec, _, hLeft, _⟩ :=
    S4NativeJetContinuousCoordinates.exists_native_jet_continuous_coordinates
      V TensorModel n I J hI hJ
  have hj : MemLp (fun p => encode I p (j.1 p)) 2 μ := jet_encode_memLp I hEnc j
  have hk : MemLp (fun p => encode I p (k.1 p)) 2 μ := jet_encode_memLp I hEnc k
  have hL : MemLp (fun p => encode I p (L p)) 2 μ := by
    apply blocks_memLp_of_coordinates
    intro i
    let proj : Blocks n →L[ℂ] Coord n := PiLp.proj 2 (fun _ : Fin 5 => Coord n) i
    have hcolj : MemLp (fun p : Sphere4 => I p (j.1 p (X p i))) 2 μ :=
      proj.comp_memLp' hj
    have hcolk : MemLp (fun p : Sphere4 => I p (k.1 p (X p i))) 2 μ :=
      proj.comp_memLp' hk
    have hαj := weighted_memLp α hα hcolj
    have hψs := weighted_memLp (fun p => mvfderiv (𝓡 4) ψ p (X p i))
      (continuous_projected_mvfderiv ψ hψ i) hs
    change MemLp (fun p : Sphere4 => I p (L p (X p i))) 2 μ
    have hValue : (fun p : Sphere4 => I p (L p (X p i))) =
        (fun p => I p (k.1 p (X p i))) + (fun p => α p • I p (j.1 p (X p i))) +
          (fun p => mvfderiv (𝓡 4) ψ p (X p i) • I p (s.1 p)) := by
      funext p
      simp only [L, Pi.add_apply, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.smulRight_apply, map_add, isometry_real_smul]
    rw [hValue]
    exact (hcolk.add hαj).add hψs
  obtain ⟨lRaw, hlRaw⟩ :=
    jet_raw_from_coordinates I J D hJI hDec (fun p A => (hLeft p A).2) L hL
  refine ⟨rRaw, lRaw, hrRaw, ?_⟩
  intro p v
  rw [hlRaw p]
  simp only [L, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply]

run_cmd recordBoundary "EXACT_AFFINE_NATIVE_SECTION_AND_DIFFERENTIAL_CORRECTION_END"

end KnotHolonomy.ProofExecution20261113.S4NativeWeightedRawSobolevPair

run_cmd IO.eprintln "B277:SOURCE_EOF:NOT_PASS"

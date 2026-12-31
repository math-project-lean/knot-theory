import KnotHolonomy.ProofExecution20261113.NativeTensorGreen
import KnotHolonomy.ProofExecution20261113.SourceNativeJetReadout
import KnotHolonomy.ProofExecution20261113.SourceSmoothTestSeparation
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Bundle Manifold MeasureTheory
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113.SourceHigherJetReadout
open KnotHolonomy.ProofExecution20261113.SourceTensorBorelReadout
open KnotHolonomy.ProofExecution20261113.SourceNativeJetReadout
open KnotHolonomy.ProofExecution20261113.SourceSmoothTestSeparation
open KnotHolonomy.ProofExecution20261113.NativeTensorGreen
open KnotHolonomy.ProofExecution20261113.TensorHSReadout
open scoped BigOperators Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise InnerProductSpace
run_cmd do let err ← IO.getStderr; err.putStrLn "WG_BOUNDARY:BEGIN:NOT_PASS"; err.flush
run_cmd Lean.logInfo "NATIVE_WEAK_GREEN:BEGIN_NOT_PASS"
namespace KnotHolonomy.ProofExecution20261113.NativeWeakGreen

local instance (K : Representative) : SecondCountableTopology (Complement K) := sourceSecondCountable K

def testReadout (K : Representative) (r : ℕ) (psi : TestFamily K r) :
    Complement K → EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) r) :=
  fun q => WithLp.toLp 2 (fun a => ⟪psi a.1 q, coefficientONB a.2⟫_ℝ)

theorem testReadout_full_value (K : Representative) (r : ℕ) :
    (fun (psi : TestFamily K r) (q : Complement K) => testReadout K r psi q) =
      (fun (psi : TestFamily K r) (q : Complement K) => WithLp.toLp 2 (fun a => ⟪psi a.1 q, coefficientONB a.2⟫_ℝ)) := rfl

theorem testReadout_contMDiff (K : Representative) (r : ℕ) (psi : TestFamily K r) :
    ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) r)) ∞
      (testReadout K r psi) := by
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, Index 3 (Module.finrank ℝ HilbertSU2) r → ℝ) ∞
      (fun q (a : Index 3 (Module.finrank ℝ HilbertSU2) r) =>
        ⟪psi a.1 q, coefficientONB a.2⟫_ℝ) := by
    apply contMDiff_pi_space.mpr
    intro a
    exact (contDiff_inner (𝕜 := ℝ) (E := HilbertSU2)).comp_contMDiff
      (((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp
        (psi a.1).contMDiff).prodMk_space contMDiff_const)
  exact ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Index 3 (Module.finrank ℝ HilbertSU2) r => ℝ)).symm.toContinuousLinearMap).contMDiff.comp hc

theorem testReadout_hasCompactSupport (K : Representative) (r : ℕ) (psi : TestFamily K r)
    (hpsi : ∀ alpha, HasCompactSupport (fun q => psi alpha q)) :
    HasCompactSupport (testReadout K r psi) := by
  classical
  have hc : IsCompact (⋃ alpha : Word r, tsupport (fun q => psi alpha q)) :=
    isCompact_iUnion (fun alpha => hpsi alpha)
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal
  · intro q hq
    by_contra hnot
    have hp (alpha : Word r) : psi alpha q = 0 := by
      have hn : q ∉ tsupport (fun q => psi alpha q) := by
        intro h
        exact hnot (mem_iUnion.mpr ⟨alpha, h⟩)
      exact (notMem_tsupport_iff_eventuallyEq.mp hn).self_of_nhds
    apply hq
    ext a
    simp [testReadout, hp]
  · exact isClosed_iUnion_of_finite (fun _ => isClosed_tsupport _)

theorem testReadout_memLp (K : Representative) (nu : ℝ) (hpos : 0 < nu)
    (r : ℕ) (psi : TestFamily K r)
    (hpsi : ∀ alpha, HasCompactSupport (fun q => psi alpha q)) :
    MemLp (testReadout K r psi) 2 (patchedConeMeasure K nu) := by
  letI : IsFiniteMeasure (patchedConeMeasure K nu) := patchedConeMeasure_isFinite K hpos
  exact (testReadout_contMDiff K r psi).continuous.memLp_of_hasCompactSupport
    (testReadout_hasCompactSupport K r psi hpsi)
theorem nativeReadout_test_pairing (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (r : ℕ) (T : Tensor (n := 3) (V := Bundle.Trivial (Complement K) HilbertSU2) r)
    (psi : TestFamily K r) (q : Complement K) :
    ⟪nativeReadout K nu hnu T q, testReadout K r psi q⟫_ℝ =
      ∑ alpha : Word r,
        ⟪T q (fun j => patchedConeFrame K nu 1 q (alpha j)), psi alpha q⟫_ℝ := by
  classical
  rw [PiLp.inner_apply]
  simp only [nativeReadout, testReadout, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, Real.inner_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro alpha ha
  simpa only [real_inner_comm] using
    (coefficientONB.sum_inner_mul_inner (T q (fun j => patchedConeFrame K nu 1 q (alpha j))) (psi alpha q))
run_cmd do let err ← IO.getStderr; err.putStrLn "WG_BOUNDARY:INVERSE_BEGIN:NOT_PASS"; err.flush
theorem testReadout_surjective_compact (K : Representative) (r : ℕ)
    (phi : Complement K → EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) r))
    (hphi : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) r)) ∞ phi)
    (hcompact : HasCompactSupport phi) :
    ∃ psi : TestFamily K r,
      (∀ alpha, HasCompactSupport (fun q => psi alpha q)) ∧ testReadout K r psi = phi := by
  classical
  let f : Word r → Complement K → HilbertSU2 := fun alpha q =>
    coefficientONB.repr.symm (WithLp.toLp 2 (fun b => phi q (alpha, b)))
  have hf (alpha : Word r) : ContMDiff (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ (f alpha) := by
    have hc : ContMDiff (𝓡 3) 𝓘(ℝ, Index 3 (Module.finrank ℝ HilbertSU2) r → ℝ) ∞
        (fun q a => phi q a) :=
      (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Index 3 (Module.finrank ℝ HilbertSU2) r => ℝ)).toContinuousLinearMap.contMDiff.comp hphi
    have hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin (Module.finrank ℝ HilbertSU2) → ℝ) ∞
        (fun q b => phi q (alpha, b)) := by
      apply contMDiff_pi_space.mpr
      intro b
      exact (contMDiff_pi_space.mp hc) (alpha, b)
    have hp : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ HilbertSU2))) ∞
        (fun q => WithLp.toLp 2 (fun b => phi q (alpha, b))) :=
      (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin (Module.finrank ℝ HilbertSU2) => ℝ)).symm.toContinuousLinearMap.contMDiff.comp hv
    exact coefficientONB.repr.symm.toContinuousLinearMap.contMDiff.comp hp
  let psi : TestFamily K r := fun alpha =>
    ⟨f alpha, (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mpr (hf alpha)⟩
  refine ⟨psi, ?_, ?_⟩
  · intro alpha
    apply hcompact.mono
    intro q hq
    contrapose! hq
    simp only [mem_support, not_not] at hq ⊢
    simp [psi, f, hq, funext_iff]
  · funext q
    ext a
    change ⟪coefficientONB.repr.symm (WithLp.toLp 2 (fun b => phi q (a.1, b))), coefficientONB a.2⟫_ℝ = phi q a
    rw [real_inner_comm, ← coefficientONB.repr_apply_apply]
    simp
theorem eq_zero_of_testReadout_inner (K : Representative) (nu : ℝ) (hpos : 0 < nu) (r : ℕ)
    (f : Lp (EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) r)) 2 (patchedConeMeasure K nu))
    (h : ∀ (psi : TestFamily K r) (hpsi : ∀ alpha, HasCompactSupport (fun q => psi alpha q)),
      ⟪f, (testReadout_memLp K nu hpos r psi hpsi).toLp (testReadout K r psi)⟫_ℝ = 0) : f = 0 := by
  apply Lp.ext
  have hz := ae_eq_zero_of_native_smooth_hilbert_tests K nu hpos f (Lp.memLp f) (by
    intro phi hphi hc
    obtain ⟨psi, hpsi, heq⟩ := testReadout_surjective_compact K r phi hphi hc
    have ht := h psi hpsi
    rw [MeasureTheory.L2.inner_def] at ht
    have hi : (∫ q, ⟪f q, testReadout K r psi q⟫_ℝ ∂patchedConeMeasure K nu) = 0 := by
      rw [← ht]
      apply integral_congr_ae
      filter_upwards [(testReadout_memLp K nu hpos r psi hpsi).coeFn_toLp] with q hq
      rw [hq]
    simpa only [heq] using hi)
  filter_upwards [hz, Lp.coeFn_zero (EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) r)) 2 (patchedConeMeasure K nu)] with q hq hzero
  exact hq.trans hzero.symm
run_cmd do let err ← IO.getStderr; err.putStrLn "WG_BOUNDARY:GREEN_BEGIN:NOT_PASS"; err.flush
variable (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
variable (A : TangentMatrixForm (𝓡 3) (M := Complement K))
variable (hA : ∀ p v, A p v ∈ su2)
variable (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞
  (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

theorem scalarNativeJet_weak_green (u : SmoothExtended K) (k : ℕ)
    (psi : TestFamily K (tensorRank 0 k + 1))
    (hpsi : ∀ alpha, HasCompactSupport (fun q => psi alpha q))
    (hlower : MemLp (scalarNativeJet K n hn A hA hreg u k) 2 (patchedConeMeasure K (n : ℝ)))
    (hupper : MemLp (scalarNativeJet K n hn A hA hreg u (k + 1)) 2 (patchedConeMeasure K (n : ℝ))) :
    let hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by simpa using hn)
    let adj := tensorAdjoint K (n : ℝ) hn A hA hreg (tensorRank 0 k) psi
    let hadj : ∀ alpha, HasCompactSupport (fun q => adj alpha q) :=
      tensorAdjoint_hasCompactSupport K (n : ℝ) hn A hA hreg (tensorRank 0 k) psi hpsi
    ⟪hupper.toLp (scalarNativeJet K n hn A hA hreg u (k + 1)),
      (testReadout_memLp K (n : ℝ) hpos _ psi hpsi).toLp (testReadout K _ psi)⟫_ℝ =
    ⟪hlower.toLp (scalarNativeJet K n hn A hA hreg u k),
      (testReadout_memLp K (n : ℝ) hpos _ adj hadj).toLp (testReadout K _ adj)⟫_ℝ := by
  dsimp only
  have hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by simpa using hn)
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have hg := (scalarJet_green_integral K A hA hreg n hn u k psi hpsi).2.2
  calc
    _ = ∫ q, ∑ alpha : Word (tensorRank 0 k + 1),
      ⟪scalarJetTensor K n hn A hA hreg u (k + 1) q
        (fun j => patchedConeFrame K (n : ℝ) 1 q (alpha j)), psi alpha q⟫_ℝ ∂patchedConeMeasure K (n : ℝ) := by
      apply integral_congr_ae
      filter_upwards [hupper.coeFn_toLp,
        (testReadout_memLp K (n : ℝ) hpos _ psi hpsi).coeFn_toLp] with q hu hp
      dsimp only [tensorRank] at ⊢
      rw [hu, hp]
      exact nativeReadout_test_pairing K (n : ℝ) hn _ _ psi q
    _ = ∫ q, ∑ gamma : Word (tensorRank 0 k),
      ⟪scalarJetTensor K n hn A hA hreg u k q
        (fun j => patchedConeFrame K (n : ℝ) 1 q (gamma j)),
        tensorAdjoint K (n : ℝ) hn A hA hreg (tensorRank 0 k) psi gamma q⟫_ℝ ∂patchedConeMeasure K (n : ℝ) := hg
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hlower.coeFn_toLp,
        (testReadout_memLp K (n : ℝ) hpos _ _
          (tensorAdjoint_hasCompactSupport K (n : ℝ) hn A hA hreg (tensorRank 0 k) psi hpsi)).coeFn_toLp] with q hu hp
      rw [hu, hp]
      exact (nativeReadout_test_pairing K (n : ℝ) hn _ _ _ q).symm
theorem oneNativeJet_weak_green (u : SmoothExtended K) (k : ℕ)
    (psi : TestFamily K (tensorRank 1 k + 1))
    (hpsi : ∀ alpha, HasCompactSupport (fun q => psi alpha q))
    (hlower : MemLp (oneNativeJet K n hn A hA hreg u k) 2 (patchedConeMeasure K (n : ℝ)))
    (hupper : MemLp (oneNativeJet K n hn A hA hreg u (k + 1)) 2 (patchedConeMeasure K (n : ℝ))) :
    let hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by simpa using hn)
    let adj := tensorAdjoint K (n : ℝ) hn A hA hreg (tensorRank 1 k) psi
    let hadj : ∀ alpha, HasCompactSupport (fun q => adj alpha q) :=
      tensorAdjoint_hasCompactSupport K (n : ℝ) hn A hA hreg (tensorRank 1 k) psi hpsi
    ⟪hupper.toLp (oneNativeJet K n hn A hA hreg u (k + 1)),
      (testReadout_memLp K (n : ℝ) hpos _ psi hpsi).toLp (testReadout K _ psi)⟫_ℝ =
    ⟪hlower.toLp (oneNativeJet K n hn A hA hreg u k),
      (testReadout_memLp K (n : ℝ) hpos _ adj hadj).toLp (testReadout K _ adj)⟫_ℝ := by
  dsimp only
  have hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by simpa using hn)
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have hg := (oneJet_green_integral K A hA hreg n hn u k psi hpsi).2.2
  calc
    _ = ∫ q, ∑ alpha : Word (tensorRank 1 k + 1),
      ⟪oneJetTensor K n hn A hA hreg u (k + 1) q
        (fun j => patchedConeFrame K (n : ℝ) 1 q (alpha j)), psi alpha q⟫_ℝ ∂patchedConeMeasure K (n : ℝ) := by
      apply integral_congr_ae
      filter_upwards [hupper.coeFn_toLp,
        (testReadout_memLp K (n : ℝ) hpos _ psi hpsi).coeFn_toLp] with q hu hp
      dsimp only [tensorRank] at ⊢
      rw [hu, hp]
      exact nativeReadout_test_pairing K (n : ℝ) hn _ _ psi q
    _ = ∫ q, ∑ gamma : Word (tensorRank 1 k),
      ⟪oneJetTensor K n hn A hA hreg u k q
        (fun j => patchedConeFrame K (n : ℝ) 1 q (gamma j)),
        tensorAdjoint K (n : ℝ) hn A hA hreg (tensorRank 1 k) psi gamma q⟫_ℝ ∂patchedConeMeasure K (n : ℝ) := hg
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hlower.coeFn_toLp,
        (testReadout_memLp K (n : ℝ) hpos _ _
          (tensorAdjoint_hasCompactSupport K (n : ℝ) hn A hA hreg (tensorRank 1 k) psi hpsi)).coeFn_toLp] with q hu hp
      rw [hu, hp]
      exact (nativeReadout_test_pairing K (n : ℝ) hn _ _ _ q).symm
run_cmd do let err ← IO.getStderr; err.putStrLn "WG_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
run_cmd Lean.logInfo "NATIVE_WEAK_GREEN:PARTIAL_SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.NativeWeakGreen







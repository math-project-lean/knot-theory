import KnotHolonomy.ProofExecution20261113.SourceNativeGraph
import KnotHolonomy.ProofExecution20261113.SourcePhysicalZeroMap
import KnotHolonomy.ProofExecution20261113.NativeWeakGreen
import Mathlib.Topology.MetricSpace.Completion

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Bundle Manifold MeasureTheory
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.GaugeGeometry
open SphereIntegration SingularAnalysis SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113.SourceSmoothTensorAdmission
open KnotHolonomy.ProofExecution20261113.SourceTensorBorelReadout
open KnotHolonomy.ProofExecution20261113.SourceTensorNormL2
open KnotHolonomy.ProofExecution20261113.SourceNativeJetReadout
open KnotHolonomy.ProofExecution20261113.SourceNativeGraph
open KnotHolonomy.ProofExecution20261113.SourcePhysicalZeroMap
open KnotHolonomy.ProofExecution20261113.NativeWeakGreen
open KnotHolonomy.ProofExecution20261113.NativeTensorGreen
open KnotHolonomy.ProofExecution20261113.TensorHSReadout
open scoped BigOperators Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise InnerProductSpace
run_cmd do let err ← IO.getStderr; err.putStrLn "B25_BOUNDARY:BEGIN:NOT_PASS"; err.flush
namespace KnotHolonomy.ProofExecution20261113.SourceNativeFaithfulness
local instance (K : Representative) : SecondCountableTopology (Complement K) := sourceSecondCountable K

variable (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))


def zeroNativeCore (k : ℕ) (u : BoundaryOrbifoldSobolev.OrbifoldCore K n ell hn A hA k) : Lp CombinedValue 2 (patchedConeMeasure K (n : ℝ)) :=
  (combinedZeroNativeReadout_memLp K n ell hn u.val u.property.1).toLp
    (combinedZeroNativeReadout K (n : ℝ) hn u.val)

theorem zeroNativeCore_full_value (k : ℕ) :
    zeroNativeCore K n ell hn A hA k = fun (u : BoundaryOrbifoldSobolev.OrbifoldCore K n ell hn A hA k) =>
      (combinedZeroNativeReadout_memLp K n ell hn u.val u.property.1).toLp
        (combinedZeroNativeReadout K (n : ℝ) hn u.val) := rfl

private theorem combined_sub (u v : SmoothExtended K) :
    combinedZeroNativeReadout K (n : ℝ) hn (u - v) =
      combinedZeroNativeReadout K (n : ℝ) hn u - combinedZeroNativeReadout K (n : ℝ) hn v := by
  funext q
  apply (WithLp.ext_iff 2).mpr
  apply Prod.ext
  · change nativeReadout K (n : ℝ) hn (BoundaryOrbifoldSobolev.scalarTensor K (u - v)) q = _
    have hs : BoundaryOrbifoldSobolev.scalarTensor K (u - v) =
        BoundaryOrbifoldSobolev.scalarTensor K u - BoundaryOrbifoldSobolev.scalarTensor K v := by
      funext p
      ext w
      simp [BoundaryOrbifoldSobolev.scalarTensor]
    rw [hs, map_sub]
    rfl
  · change nativeReadout K (n : ℝ) hn (BoundaryOrbifoldSobolev.oneTensor K (u - v).2) q = _
    have hs : BoundaryOrbifoldSobolev.oneTensor K (u - v).2 =
        BoundaryOrbifoldSobolev.oneTensor K u.2 - BoundaryOrbifoldSobolev.oneTensor K v.2 := by
      funext p
      ext w
      change (u.2 p - v.2 p) (w 0) = u.2 p (w 0) - v.2 p (w 0)
      rfl
    rw [hs, map_sub]
    rfl

theorem zeroNativeCore_dist (k : ℕ) (u v : BoundaryOrbifoldSobolev.OrbifoldCore K n ell hn A hA k) :
    dist (zeroNativeCore K n ell hn A hA k u) (zeroNativeCore K n ell hn A hA k v) =
      dist (BoundaryOrbifoldSobolev.physicalValue K n ell hn u.val u.property.1)
        (BoundaryOrbifoldSobolev.physicalValue K n ell hn v.val v.property.1) := by
  let ru : regularCore K n ell := ⟨u.val, u.property.1⟩
  let rv : regularCore K n ell := ⟨v.val, v.property.1⟩
  have hd : BoundaryOrbifoldSobolev.OrbifoldSmooth K n ell (u.val - v.val) := (ru - rv).property
  have hm := combinedZeroNativeReadout_memLp K n ell hn (u.val - v.val) hd
  have he : hm.toLp (combinedZeroNativeReadout K (n : ℝ) hn (u.val - v.val)) =
      zeroNativeCore K n ell hn A hA k u - zeroNativeCore K n ell hn A hA k v := by
    apply Lp.ext
    filter_upwards [hm.coeFn_toLp,
      (combinedZeroNativeReadout_memLp K n ell hn u.val u.property.1).coeFn_toLp,
      (combinedZeroNativeReadout_memLp K n ell hn v.val v.property.1).coeFn_toLp,
      Lp.coeFn_sub (zeroNativeCore K n ell hn A hA k u) (zeroNativeCore K n ell hn A hA k v)] with q hdq huq hvq hsub
    change _ = _ at hdq huq hvq hsub ⊢
    rw [hsub, hdq]
    change _ = (combinedZeroNativeReadout_memLp K n ell hn u.val u.property.1).toLp _ q -
      (combinedZeroNativeReadout_memLp K n ell hn v.val v.property.1).toLp _ q
    rw [huq, hvq]
    exact congrFun (combined_sub K n hn u.val v.val) q
  have hp : BoundaryOrbifoldSobolev.physicalValue K n ell hn (u.val - v.val) hd =
      BoundaryOrbifoldSobolev.physicalValue K n ell hn u.val u.property.1 -
        BoundaryOrbifoldSobolev.physicalValue K n ell hn v.val v.property.1 := by
    exact map_sub (physicalZero K n ell hn) ru rv
  rw [dist_eq_norm, dist_eq_norm, ← he, ← hp]
  exact combinedZeroNativeReadout_toLp_norm K n ell hn (u.val - v.val) hd

private theorem zeroNativeCore_lipschitz (k : ℕ) : LipschitzWith 1 (zeroNativeCore K n ell hn A hA k) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [zeroNativeCore_dist]
  change dist (BoundaryOrbifoldSobolev.orbifoldJetLpMap K n ell hn A hA k u).fst
    (BoundaryOrbifoldSobolev.orbifoldJetLpMap K n ell hn A hA k v).fst ≤
      (1 : ℝ) * dist (BoundaryOrbifoldSobolev.orbifoldJetLpMap K n ell hn A hA k u)
        (BoundaryOrbifoldSobolev.orbifoldJetLpMap K n ell hn A hA k v)
  simpa using WithLp.dist_fst_le (BoundaryOrbifoldSobolev.orbifoldJetLpMap K n ell hn A hA k u)
    (BoundaryOrbifoldSobolev.orbifoldJetLpMap K n ell hn A hA k v)

def zeroNativeCompletion (k : ℕ) : BoundaryOrbifoldSobolev.Sobolev K n ell hn A hA k → Lp CombinedValue 2 (patchedConeMeasure K (n : ℝ)) :=
  UniformSpace.Completion.extension (zeroNativeCore K n ell hn A hA k)

theorem zeroNativeCompletion_full_value (k : ℕ) :
    zeroNativeCompletion K n ell hn A hA k =
      UniformSpace.Completion.extension (zeroNativeCore K n ell hn A hA k) := rfl

theorem zeroNativeCompletion_coe (k : ℕ) (u : BoundaryOrbifoldSobolev.OrbifoldCore K n ell hn A hA k) :
    zeroNativeCompletion K n ell hn A hA k (u : BoundaryOrbifoldSobolev.Sobolev K n ell hn A hA k) =
      zeroNativeCore K n ell hn A hA k u :=
  UniformSpace.Completion.extension_coe (zeroNativeCore_lipschitz K n ell hn A hA k).uniformContinuous u

theorem zeroNativeCompletion_dist (k : ℕ)
    (x y : BoundaryOrbifoldSobolev.Sobolev K n ell hn A hA k) :
    dist (zeroNativeCompletion K n ell hn A hA k x) (zeroNativeCompletion K n ell hn A hA k y) =
      dist (BoundaryOrbifoldSobolev.realization K n ell hn A hA k x)
        (BoundaryOrbifoldSobolev.realization K n ell hn A hA k y) := by
  refine UniformSpace.Completion.induction_on₂ (p := fun x y =>
    dist (zeroNativeCompletion K n ell hn A hA k x) (zeroNativeCompletion K n ell hn A hA k y) =
      dist (BoundaryOrbifoldSobolev.realization K n ell hn A hA k x)
        (BoundaryOrbifoldSobolev.realization K n ell hn A hA k y)) x y ?_ ?_
  · apply isClosed_eq
    · exact (((UniformSpace.Completion.continuous_extension :
          Continuous (zeroNativeCompletion K n ell hn A hA k)).comp continuous_fst).dist
        ((UniformSpace.Completion.continuous_extension :
          Continuous (zeroNativeCompletion K n ell hn A hA k)).comp continuous_snd))
    · exact (((BoundaryOrbifoldSobolev.realization_continuous K n ell hn A hA k).comp continuous_fst).dist
        ((BoundaryOrbifoldSobolev.realization_continuous K n ell hn A hA k).comp continuous_snd))
  · intro u v
    rw [zeroNativeCompletion_coe, zeroNativeCompletion_coe,
      BoundaryOrbifoldSobolev.realization_coe, BoundaryOrbifoldSobolev.realization_coe]
    exact zeroNativeCore_dist K n ell hn A hA k u v
run_cmd do let err ← IO.getStderr; err.putStrLn "B25_BOUNDARY:ZERO_COMPLETION:NOT_PASS"; err.flush

private def scalarZero (k : ℕ) (x : BoundaryOrbifoldSobolev.Sobolev K n ell hn A hA k) :=
  ((WithLp.fstL 2 ℝ
    (EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) 0))
    (EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) 1))).compLpL
      2 (patchedConeMeasure K (n : ℝ))) (zeroNativeCompletion K n ell hn A hA k x)

private def oneZero (k : ℕ) (x : BoundaryOrbifoldSobolev.Sobolev K n ell hn A hA k) :=
  ((WithLp.sndL 2 ℝ
    (EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) 0))
    (EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) 1))).compLpL
      2 (patchedConeMeasure K (n : ℝ))) (zeroNativeCompletion K n ell hn A hA k x)

private def scalarPositive (k : ℕ) (j : Fin k)
    (x : BoundaryOrbifoldSobolev.Sobolev K n ell hn A hA k) :=
  ((nativeCompletionMap K n ell hn A hA hreg k x).snd j).fst

private def onePositive (k : ℕ) (j : Fin k)
    (x : BoundaryOrbifoldSobolev.Sobolev K n ell hn A hA k) :=
  ((nativeCompletionMap K n ell hn A hA hreg k x).snd j).snd

private theorem scalarZero_memLp (u : SmoothExtended K)
    (hu : BoundaryOrbifoldSobolev.OrbifoldSmooth K n ell u) :
    MemLp (scalarNativeJet K n hn A hA hreg u 0) 2 (patchedConeMeasure K (n : ℝ)) := by
  have hm := (combinedZeroNativeReadout_memLp K n ell hn u hu).continuousLinearMap_comp
    (WithLp.fstL 2 ℝ
      (EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) 0))
      (EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) 1)))
  exact hm

private theorem oneZero_memLp (u : SmoothExtended K)
    (hu : BoundaryOrbifoldSobolev.OrbifoldSmooth K n ell u) :
    MemLp (oneNativeJet K n hn A hA hreg u 0) 2 (patchedConeMeasure K (n : ℝ)) := by
  have hm := (combinedZeroNativeReadout_memLp K n ell hn u hu).continuousLinearMap_comp
    (WithLp.sndL 2 ℝ
      (EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) 0))
      (EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) 1)))
  exact hm

private theorem scalarZero_coe (k : ℕ)
    (u : BoundaryOrbifoldSobolev.OrbifoldCore K n ell hn A hA k) :
    scalarZero K n ell hn A hA k (u : BoundaryOrbifoldSobolev.Sobolev K n ell hn A hA k) =
      (scalarZero_memLp K n ell hn A hA hreg u.val u.property.1).toLp
        (scalarNativeJet K n hn A hA hreg u.val 0) := by
  rw [scalarZero, zeroNativeCompletion_coe]
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLpL
      (WithLp.fstL 2 ℝ
        (EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) 0))
        (EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) 1)))
        (zeroNativeCore K n ell hn A hA k u),
    (combinedZeroNativeReadout_memLp K n ell hn u.val u.property.1).coeFn_toLp,
    (scalarZero_memLp K n ell hn A hA hreg u.val u.property.1).coeFn_toLp] with q hq hc hs
  rw [hq]
  change (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) 0))
    (EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) 1)))
      ((combinedZeroNativeReadout_memLp K n ell hn u.val u.property.1).toLp _ q) = _
  rw [hc, hs]
  rfl

private theorem oneZero_coe (k : ℕ)
    (u : BoundaryOrbifoldSobolev.OrbifoldCore K n ell hn A hA k) :
    oneZero K n ell hn A hA k (u : BoundaryOrbifoldSobolev.Sobolev K n ell hn A hA k) =
      (oneZero_memLp K n ell hn A hA hreg u.val u.property.1).toLp
        (oneNativeJet K n hn A hA hreg u.val 0) := by
  rw [oneZero, zeroNativeCompletion_coe]
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLpL
      (WithLp.sndL 2 ℝ
        (EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) 0))
        (EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) 1)))
        (zeroNativeCore K n ell hn A hA k u),
    (combinedZeroNativeReadout_memLp K n ell hn u.val u.property.1).coeFn_toLp,
    (oneZero_memLp K n ell hn A hA hreg u.val u.property.1).coeFn_toLp] with q hq hc hs
  rw [hq]
  change (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) 0))
    (EuclideanSpace ℝ (Index 3 (Module.finrank ℝ HilbertSU2) 1)))
      ((combinedZeroNativeReadout_memLp K n ell hn u.val u.property.1).toLp _ q) = _
  rw [hc, hs]
  rfl
private theorem scalarPositive_coe (k : ℕ) (j : Fin k)
    (u : BoundaryOrbifoldSobolev.OrbifoldCore K n ell hn A hA k) :
    scalarPositive K n ell hn A hA hreg k j
        (u : BoundaryOrbifoldSobolev.Sobolev K n ell hn A hA k) =
      (scalarJet_native_memLp K n hn A hA hreg u.val (j.val + 1) (u.property.2.1 j)).toLp
        (scalarNativeJet K n hn A hA hreg u.val (j.val + 1)) := by
  simp only [scalarPositive, nativeCompletionMap_coe, nativeOrbifoldJetLpMap,
    WithLp.fst, WithLp.snd, WithLp.ofLp_toLp, PiLp.toLp_apply]

private theorem onePositive_coe (k : ℕ) (j : Fin k)
    (u : BoundaryOrbifoldSobolev.OrbifoldCore K n ell hn A hA k) :
    onePositive K n ell hn A hA hreg k j
        (u : BoundaryOrbifoldSobolev.Sobolev K n ell hn A hA k) =
      (oneJet_native_memLp K n hn A hA hreg u.val (j.val + 1) (u.property.2.2 j)).toLp
        (oneNativeJet K n hn A hA hreg u.val (j.val + 1)) := by
  simp only [onePositive, nativeCompletionMap_coe, nativeOrbifoldJetLpMap,
    WithLp.fst, WithLp.snd, WithLp.ofLp_toLp, PiLp.toLp_apply]
private theorem scalarZero_eq_of_realization_eq (k : ℕ)
    (x y : BoundaryOrbifoldSobolev.Sobolev K n ell hn A hA k)
    (hxy : BoundaryOrbifoldSobolev.realization K n ell hn A hA k x =
      BoundaryOrbifoldSobolev.realization K n ell hn A hA k y) :
    scalarZero K n ell hn A hA k x = scalarZero K n ell hn A hA k y := by
  have hz : zeroNativeCompletion K n ell hn A hA k x = zeroNativeCompletion K n ell hn A hA k y := by
    apply dist_eq_zero.mp
    rw [zeroNativeCompletion_dist, hxy, dist_self]
  simp only [scalarZero, hz]

private theorem oneZero_eq_of_realization_eq (k : ℕ)
    (x y : BoundaryOrbifoldSobolev.Sobolev K n ell hn A hA k)
    (hxy : BoundaryOrbifoldSobolev.realization K n ell hn A hA k x =
      BoundaryOrbifoldSobolev.realization K n ell hn A hA k y) :
    oneZero K n ell hn A hA k x = oneZero K n ell hn A hA k y := by
  have hz : zeroNativeCompletion K n ell hn A hA k x = zeroNativeCompletion K n ell hn A hA k y := by
    apply dist_eq_zero.mp
    rw [zeroNativeCompletion_dist, hxy, dist_self]
  simp only [oneZero, hz]
run_cmd do let err ← IO.getStderr; err.putStrLn "B25_BOUNDARY:GREEN_BEGIN:NOT_PASS"; err.flush
private theorem scalarGreenZero_extended (k : ℕ) (hk : 0 < k)
    (psi : TestFamily K 1) (hpsi : ∀ alpha, HasCompactSupport (fun q => psi alpha q))
    (x : BoundaryOrbifoldSobolev.Sobolev K n ell hn A hA k) :
    let hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by simpa using hn)
    let adj := tensorAdjoint K (n : ℝ) hn A hA hreg 0 psi
    let hadj : ∀ alpha, HasCompactSupport (fun q => adj alpha q) :=
      tensorAdjoint_hasCompactSupport K (n : ℝ) hn A hA hreg 0 psi hpsi
    ⟪scalarPositive K n ell hn A hA hreg k ⟨0, hk⟩ x,
      (testReadout_memLp K (n : ℝ) hpos 1 psi hpsi).toLp (testReadout K 1 psi)⟫_ℝ =
    ⟪scalarZero K n ell hn A hA k x,
      (testReadout_memLp K (n : ℝ) hpos 0 adj hadj).toLp (testReadout K 0 adj)⟫_ℝ := by
  dsimp only
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    apply isClosed_eq
    · have hncont := (nativeCompletionMap_isometry K n ell hn A hA hreg k).continuous
      have hp : Continuous (scalarPositive K n ell hn A hA hreg k ⟨0, hk⟩) := by
        unfold scalarPositive
        fun_prop
      exact hp.inner continuous_const
    · have hzcont : Continuous (zeroNativeCompletion K n ell hn A hA k) :=
        UniformSpace.Completion.continuous_extension
      have hp : Continuous (scalarZero K n ell hn A hA k) := by
        unfold scalarZero
        fun_prop
      exact hp.inner continuous_const
  | ih u =>
    rw [scalarPositive_coe, scalarZero_coe]
    exact scalarNativeJet_weak_green K n hn A hA hreg u.val 0 psi hpsi
      (scalarZero_memLp K n ell hn A hA hreg u.val u.property.1)
      (scalarJet_native_memLp K n hn A hA hreg u.val 1 (u.property.2.1 ⟨0, hk⟩))
private theorem oneGreenZero_extended (k : ℕ) (hk : 0 < k)
    (psi : TestFamily K 2) (hpsi : ∀ alpha, HasCompactSupport (fun q => psi alpha q))
    (x : BoundaryOrbifoldSobolev.Sobolev K n ell hn A hA k) :
    let hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by simpa using hn)
    let adj := tensorAdjoint K (n : ℝ) hn A hA hreg 1 psi
    let hadj : ∀ alpha, HasCompactSupport (fun q => adj alpha q) :=
      tensorAdjoint_hasCompactSupport K (n : ℝ) hn A hA hreg 1 psi hpsi
    ⟪onePositive K n ell hn A hA hreg k ⟨0, hk⟩ x,
      (testReadout_memLp K (n : ℝ) hpos 2 psi hpsi).toLp (testReadout K 2 psi)⟫_ℝ =
    ⟪oneZero K n ell hn A hA k x,
      (testReadout_memLp K (n : ℝ) hpos 1 adj hadj).toLp (testReadout K 1 adj)⟫_ℝ := by
  dsimp only
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    apply isClosed_eq
    · have hncont := (nativeCompletionMap_isometry K n ell hn A hA hreg k).continuous
      have hp : Continuous (onePositive K n ell hn A hA hreg k ⟨0, hk⟩) := by
        unfold onePositive
        fun_prop
      exact hp.inner continuous_const
    · have hzcont : Continuous (zeroNativeCompletion K n ell hn A hA k) :=
        UniformSpace.Completion.continuous_extension
      have hp : Continuous (oneZero K n ell hn A hA k) := by
        unfold oneZero
        fun_prop
      exact hp.inner continuous_const
  | ih u =>
    rw [onePositive_coe, oneZero_coe]
    exact oneNativeJet_weak_green K n hn A hA hreg u.val 0 psi hpsi
      (oneZero_memLp K n ell hn A hA hreg u.val u.property.1)
      (oneJet_native_memLp K n hn A hA hreg u.val 1 (u.property.2.2 ⟨0, hk⟩))
private theorem scalarGreenPositive_extended (k : ℕ) (j : Fin k) (hj : j.val + 1 < k)
    (psi : TestFamily K (tensorRank 0 (j.val + 1) + 1))
    (hpsi : ∀ alpha, HasCompactSupport (fun q => psi alpha q))
    (x : BoundaryOrbifoldSobolev.Sobolev K n ell hn A hA k) :
    let hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by simpa using hn)
    let adj := tensorAdjoint K (n : ℝ) hn A hA hreg (tensorRank 0 (j.val + 1)) psi
    let hadj : ∀ alpha, HasCompactSupport (fun q => adj alpha q) :=
      tensorAdjoint_hasCompactSupport K (n : ℝ) hn A hA hreg (tensorRank 0 (j.val + 1)) psi hpsi
    ⟪scalarPositive K n ell hn A hA hreg k ⟨j.val + 1, hj⟩ x,
      (testReadout_memLp K (n : ℝ) hpos _ psi hpsi).toLp (testReadout K _ psi)⟫_ℝ =
    ⟪scalarPositive K n ell hn A hA hreg k j x,
      (testReadout_memLp K (n : ℝ) hpos _ adj hadj).toLp (testReadout K _ adj)⟫_ℝ := by
  dsimp only
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    apply isClosed_eq
    · have hncont := (nativeCompletionMap_isometry K n ell hn A hA hreg k).continuous
      have hp : Continuous (scalarPositive K n ell hn A hA hreg k ⟨j.val + 1, hj⟩) := by
        unfold scalarPositive
        fun_prop
      exact hp.inner continuous_const
    · have hncont := (nativeCompletionMap_isometry K n ell hn A hA hreg k).continuous
      have hp : Continuous (scalarPositive K n ell hn A hA hreg k j) := by
        unfold scalarPositive
        fun_prop
      exact hp.inner continuous_const
  | ih u =>
    rw [scalarPositive_coe, scalarPositive_coe]
    exact scalarNativeJet_weak_green K n hn A hA hreg u.val (j.val + 1) psi hpsi
      (scalarJet_native_memLp K n hn A hA hreg u.val (j.val + 1) (u.property.2.1 j))
      (scalarJet_native_memLp K n hn A hA hreg u.val ((j.val + 1) + 1)
        (u.property.2.1 ⟨j.val + 1, hj⟩))
private theorem oneGreenPositive_extended (k : ℕ) (j : Fin k) (hj : j.val + 1 < k)
    (psi : TestFamily K (tensorRank 1 (j.val + 1) + 1))
    (hpsi : ∀ alpha, HasCompactSupport (fun q => psi alpha q))
    (x : BoundaryOrbifoldSobolev.Sobolev K n ell hn A hA k) :
    let hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by simpa using hn)
    let adj := tensorAdjoint K (n : ℝ) hn A hA hreg (tensorRank 1 (j.val + 1)) psi
    let hadj : ∀ alpha, HasCompactSupport (fun q => adj alpha q) :=
      tensorAdjoint_hasCompactSupport K (n : ℝ) hn A hA hreg (tensorRank 1 (j.val + 1)) psi hpsi
    ⟪onePositive K n ell hn A hA hreg k ⟨j.val + 1, hj⟩ x,
      (testReadout_memLp K (n : ℝ) hpos _ psi hpsi).toLp (testReadout K _ psi)⟫_ℝ =
    ⟪onePositive K n ell hn A hA hreg k j x,
      (testReadout_memLp K (n : ℝ) hpos _ adj hadj).toLp (testReadout K _ adj)⟫_ℝ := by
  dsimp only
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    apply isClosed_eq
    · have hncont := (nativeCompletionMap_isometry K n ell hn A hA hreg k).continuous
      have hp : Continuous (onePositive K n ell hn A hA hreg k ⟨j.val + 1, hj⟩) := by
        unfold onePositive
        fun_prop
      exact hp.inner continuous_const
    · have hncont := (nativeCompletionMap_isometry K n ell hn A hA hreg k).continuous
      have hp : Continuous (onePositive K n ell hn A hA hreg k j) := by
        unfold onePositive
        fun_prop
      exact hp.inner continuous_const
  | ih u =>
    rw [onePositive_coe, onePositive_coe]
    exact oneNativeJet_weak_green K n hn A hA hreg u.val (j.val + 1) psi hpsi
      (oneJet_native_memLp K n hn A hA hreg u.val (j.val + 1) (u.property.2.2 j))
      (oneJet_native_memLp K n hn A hA hreg u.val ((j.val + 1) + 1)
        (u.property.2.2 ⟨j.val + 1, hj⟩))
run_cmd do let err ← IO.getStderr; err.putStrLn "B25_BOUNDARY:INDUCTION_BEGIN:NOT_PASS"; err.flush
private theorem scalarPositive_eq_of_realization_eq (k : ℕ)
    (x y : BoundaryOrbifoldSobolev.Sobolev K n ell hn A hA k)
    (hxy : BoundaryOrbifoldSobolev.realization K n ell hn A hA k x =
      BoundaryOrbifoldSobolev.realization K n ell hn A hA k y) :
    ∀ j : Fin k, scalarPositive K n ell hn A hA hreg k j x =
      scalarPositive K n ell hn A hA hreg k j y := by
  have hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by simpa using hn)
  have hmain (m : ℕ) : ∀ (hm : m < k),
      scalarPositive K n ell hn A hA hreg k ⟨m, hm⟩ x =
        scalarPositive K n ell hn A hA hreg k ⟨m, hm⟩ y := by
    induction m with
    | zero =>
      intro hm
      apply sub_eq_zero.mp
      apply eq_zero_of_testReadout_inner K (n : ℝ) hpos (tensorRank 0 1)
      intro psi hpsi
      rw [inner_sub_left]
      change ⟪_, (testReadout_memLp K (n : ℝ) hpos 1 psi hpsi).toLp (testReadout K 1 psi)⟫_ℝ -
        ⟪_, (testReadout_memLp K (n : ℝ) hpos 1 psi hpsi).toLp (testReadout K 1 psi)⟫_ℝ = 0
      rw [scalarGreenZero_extended K n ell hn A hA hreg k hm psi hpsi x,
        scalarGreenZero_extended K n ell hn A hA hreg k hm psi hpsi y,
        scalarZero_eq_of_realization_eq K n ell hn A hA k x y hxy, sub_self]
    | succ m ih =>
      intro hm
      have hp : m < k := by omega
      apply sub_eq_zero.mp
      apply eq_zero_of_testReadout_inner K (n : ℝ) hpos (tensorRank 0 ((m + 1) + 1))
      intro psi hpsi
      rw [inner_sub_left]
      rw [scalarGreenPositive_extended K n ell hn A hA hreg k ⟨m, hp⟩ hm psi hpsi x,
        scalarGreenPositive_extended K n ell hn A hA hreg k ⟨m, hp⟩ hm psi hpsi y,
        ih hp, sub_self]
  intro j
  exact hmain j.val j.isLt
private theorem onePositive_eq_of_realization_eq (k : ℕ)
    (x y : BoundaryOrbifoldSobolev.Sobolev K n ell hn A hA k)
    (hxy : BoundaryOrbifoldSobolev.realization K n ell hn A hA k x =
      BoundaryOrbifoldSobolev.realization K n ell hn A hA k y) :
    ∀ j : Fin k, onePositive K n ell hn A hA hreg k j x =
      onePositive K n ell hn A hA hreg k j y := by
  have hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by simpa using hn)
  have hmain (m : ℕ) : ∀ (hm : m < k),
      onePositive K n ell hn A hA hreg k ⟨m, hm⟩ x =
        onePositive K n ell hn A hA hreg k ⟨m, hm⟩ y := by
    induction m with
    | zero =>
      intro hm
      apply sub_eq_zero.mp
      apply eq_zero_of_testReadout_inner K (n : ℝ) hpos (tensorRank 1 1)
      intro psi hpsi
      rw [inner_sub_left]
      change ⟪_, (testReadout_memLp K (n : ℝ) hpos 2 psi hpsi).toLp (testReadout K 2 psi)⟫_ℝ -
        ⟪_, (testReadout_memLp K (n : ℝ) hpos 2 psi hpsi).toLp (testReadout K 2 psi)⟫_ℝ = 0
      rw [oneGreenZero_extended K n ell hn A hA hreg k hm psi hpsi x,
        oneGreenZero_extended K n ell hn A hA hreg k hm psi hpsi y,
        oneZero_eq_of_realization_eq K n ell hn A hA k x y hxy, sub_self]
    | succ m ih =>
      intro hm
      have hp : m < k := by omega
      apply sub_eq_zero.mp
      apply eq_zero_of_testReadout_inner K (n : ℝ) hpos (tensorRank 1 ((m + 1) + 1))
      intro psi hpsi
      rw [inner_sub_left]
      rw [oneGreenPositive_extended K n ell hn A hA hreg k ⟨m, hp⟩ hm psi hpsi x,
        oneGreenPositive_extended K n ell hn A hA hreg k ⟨m, hp⟩ hm psi hpsi y,
        ih hp, sub_self]
  intro j
  exact hmain j.val j.isLt
theorem realization_injective
    (hreg : ContMDiff ((𝓡 3).tangent) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) (k : ℕ) :
    Function.Injective (BoundaryOrbifoldSobolev.realization K n ell hn A hA k) := by
  intro x y hxy
  apply nativeCompletionMap_injective K n ell hn A hA hreg k
  apply (WithLp.ext_iff 2).mpr
  apply Prod.ext
  · change (nativeCompletionMap K n ell hn A hA hreg k x).fst =
      (nativeCompletionMap K n ell hn A hA hreg k y).fst
    rw [nativeCompletionMap_fst_eq_realization, nativeCompletionMap_fst_eq_realization, hxy]
  · change (nativeCompletionMap K n ell hn A hA hreg k x).snd =
      (nativeCompletionMap K n ell hn A hA hreg k y).snd
    apply PiLp.ext
    intro j
    apply (WithLp.ext_iff 2).mpr
    apply Prod.ext
    · exact scalarPositive_eq_of_realization_eq K n ell hn A hA hreg k x y hxy j
    · exact onePositive_eq_of_realization_eq K n ell hn A hA hreg k x y hxy j
run_cmd do let err ← IO.getStderr; err.putStrLn "B25_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.SourceNativeFaithfulness
















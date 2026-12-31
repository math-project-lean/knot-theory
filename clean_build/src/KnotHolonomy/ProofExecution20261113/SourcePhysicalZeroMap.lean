import KnotHolonomy.FullContracts20261013.BoundaryOrbifoldSobolev

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.SourcePhysicalZeroMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development
open SphereIntegration ReferenceConnection SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open SingularAnalysis.CompatibleCover
open KnotHolonomy.FullContracts20261013.BoundaryOrbifoldSobolev

run_cmd Lean.logInfo "SOURCE_ZERO_BEGIN_NOT_PASS"

private theorem cover_add (K : Representative) (n ell : ℕ)
    (u v : SmoothExtended K) (x : nativeTubeSourceOpen K) :
    regularCoverCoefficients K n ell (smoothNativeField K (u + v)) x =
      regularCoverCoefficients K n ell (smoothNativeField K u) x +
      regularCoverCoefficients K n ell (smoothNativeField K v) x := by
  rw [regularCoverCoefficients, regularCoverCoefficients, regularCoverCoefficients, ← map_add]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [coveredExtendedCoefficients, nativeTubeCoveredPairCoefficients, smoothNativeField]

private theorem cover_smul (K : Representative) (n ell : ℕ)
    (r : ℝ) (u : SmoothExtended K) (x : nativeTubeSourceOpen K) :
    regularCoverCoefficients K n ell (smoothNativeField K (r • u)) x =
      r • regularCoverCoefficients K n ell (smoothNativeField K u) x := by
  rw [regularCoverCoefficients, regularCoverCoefficients, ← map_smul]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [coveredExtendedCoefficients, nativeTubeCoveredPairCoefficients, smoothNativeField]

private theorem cover_zero (K : Representative) (n ell : ℕ) (x : nativeTubeSourceOpen K) :
    regularCoverCoefficients K n ell (smoothNativeField K 0) x = 0 := by
  rw [regularCoverCoefficients, ← map_zero (extendedGauge (killingGauge ell x.1.2))]
  congr 1
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [coveredExtendedCoefficients, nativeTubeCoveredPairCoefficients, smoothNativeField]

def regularCore (K : Representative) (n ell : ℕ) : Submodule ℝ (SmoothExtended K) where
  carrier := {u | RegularCoverSmooth K n ell (smoothNativeField K u)}
  zero_mem' := by
    refine ⟨innerRadius K, innerRadius_pos K, le_rfl, (fun _ => 0), ?_, ?_⟩
    · exact contMDiffOn_const
    · intro x hx
      exact (cover_zero K n ell x).symm
  add_mem' := by
    intro u v hu hv
    obtain ⟨R, hR, hRi, F, hF, hmatchF⟩ := hu
    obtain ⟨S, hS, hSi, G, hG, hmatchG⟩ := hv
    refine ⟨min R S, lt_min hR hS, (min_le_left _ _).trans hRi,
      (fun x => F x + G x), ?_, ?_⟩
    · exact (hF.mono (by intro x hx; exact (show ‖x.2‖ < min R S from hx).trans_le (min_le_left _ _))).add
        (hG.mono (by intro x hx; exact (show ‖x.2‖ < min R S from hx).trans_le (min_le_right _ _)))
    · intro x hx
      change F (x : Source) + G (x : Source) = _
      rw [hmatchF x (hx.trans_le (min_le_left _ _)),
        hmatchG x (hx.trans_le (min_le_right _ _)), cover_add]
  smul_mem' := by
    intro r u hu
    obtain ⟨R, hR, hRi, F, hF, hmatch⟩ := hu
    refine ⟨R, hR, hRi, (fun x => r • F x), ?_, ?_⟩
    · exact (r • ContinuousLinearMap.id ℝ RealForm).contDiff.contMDiff.comp_contMDiffOn hF
    · intro x hx
      change r • F (x : Source) = _
      rw [hmatch x hx, cover_smul]

run_cmd Lean.logInfo "SOURCE_ZERO_CORE_NOT_PASS"

private theorem coords_add (K : Representative) (nu : ℝ) (u v : SmoothExtended K)
    (p : Complement K) :
    fieldCoordinates K nu 1 (smoothNativeField K (u + v)) p =
      fieldCoordinates K nu 1 (smoothNativeField K u) p +
      fieldCoordinates K nu 1 (smoothNativeField K v) p := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [fieldCoordinates, fiberCoordinates, smoothNativeField]

private theorem coords_smul (K : Representative) (nu : ℝ) (r : ℝ) (u : SmoothExtended K)
    (p : Complement K) :
    fieldCoordinates K nu 1 (smoothNativeField K (r • u)) p =
      r • fieldCoordinates K nu 1 (smoothNativeField K u) p := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [fieldCoordinates, fiberCoordinates, smoothNativeField]

def physicalZero (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0) :
    regularCore K n ell →ₗ[ℝ] H K (n : ℝ) where
  toFun u := physicalValue K n ell hn u.val u.property
  map_add' u v := by
    change toH K (n : ℝ) 1 (smoothNativeField K (u.val + v.val)) _ =
      toH K (n : ℝ) 1 (smoothNativeField K u.val) _ +
      toH K (n : ℝ) 1 (smoothNativeField K v.val) _
    apply Lp.ext
    filter_upwards [toH_ae K (n : ℝ) 1 (smoothNativeField K (u.val + v.val))
      (regularCoverSmooth_memL2 K (by exact_mod_cast hn) ell 1 _ (u + v).property),
      toH_ae K (n : ℝ) 1 (smoothNativeField K u.val)
      (regularCoverSmooth_memL2 K (by exact_mod_cast hn) ell 1 _ u.property),
      toH_ae K (n : ℝ) 1 (smoothNativeField K v.val)
      (regularCoverSmooth_memL2 K (by exact_mod_cast hn) ell 1 _ v.property),
      Lp.coeFn_add (toH K (n : ℝ) 1 (smoothNativeField K u.val)
        (regularCoverSmooth_memL2 K (by exact_mod_cast hn) ell 1 _ u.property))
        (toH K (n : ℝ) 1 (smoothNativeField K v.val)
        (regularCoverSmooth_memL2 K (by exact_mod_cast hn) ell 1 _ v.property))] with p hp hu hv ha
    change _ = _ at hp hu hv ha ⊢
    rw [hp, ha]
    change _ = (toH K (n : ℝ) 1 (smoothNativeField K u.val) _) p +
      (toH K (n : ℝ) 1 (smoothNativeField K v.val) _) p
    rw [hu, hv]
    exact coords_add K (n : ℝ) u.val v.val p
  map_smul' r u := by
    change toH K (n : ℝ) 1 (smoothNativeField K (r • u.val)) _ =
      r • toH K (n : ℝ) 1 (smoothNativeField K u.val) _
    apply Lp.ext
    filter_upwards [toH_ae K (n : ℝ) 1 (smoothNativeField K (r • u.val))
      (regularCoverSmooth_memL2 K (by exact_mod_cast hn) ell 1 _ (r • u).property),
      toH_ae K (n : ℝ) 1 (smoothNativeField K u.val)
      (regularCoverSmooth_memL2 K (by exact_mod_cast hn) ell 1 _ u.property),
      Lp.coeFn_smul r (toH K (n : ℝ) 1 (smoothNativeField K u.val)
        (regularCoverSmooth_memL2 K (by exact_mod_cast hn) ell 1 _ u.property))] with p hp hu hs
    change _ = _ at hp hu hs ⊢
    rw [hp, hs]
    change _ = r • (toH K (n : ℝ) 1 (smoothNativeField K u.val) _) p
    rw [hu]
    exact coords_smul K (n : ℝ) r u.val p

run_cmd Lean.logInfo "SOURCE_ZERO_PHYSICAL_NOT_PASS"

private def data_regularCore_type : ∀ (K : Representative) (n ell : ℕ), Submodule ℝ (SmoothExtended K) := @regularCore

private def data_physicalZero_type : ∀ (K : Representative) (n ell : ℕ), (hn : (n : ℝ) ≠ 0) → regularCore K n ell →ₗ[ℝ] H K (n : ℝ) := @physicalZero

@[simp] theorem physicalZero_apply (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (u : regularCore K n ell) :
    physicalZero K n ell hn u = physicalValue K n ell hn u.val u.property := rfl

@[simp] theorem regularCore_mem (K : Representative) (n ell : ℕ) (u : SmoothExtended K) :
    u ∈ regularCore K n ell ↔ RegularCoverSmooth K n ell (smoothNativeField K u) := Iff.rfl

theorem physicalZero_whole (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0) :
    (physicalZero K n ell hn : regularCore K n ell → H K (n : ℝ)) =
      (fun u => physicalValue K n ell hn u.val u.property) := rfl

theorem physicalZero_add (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (u v : regularCore K n ell) :
    physicalZero K n ell hn (u + v) = physicalZero K n ell hn u + physicalZero K n ell hn v :=
  map_add (physicalZero K n ell hn) u v

theorem physicalZero_smul (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (r : ℝ) (u : regularCore K n ell) :
    physicalZero K n ell hn (r • u) = r • physicalZero K n ell hn u :=
  map_smul (physicalZero K n ell hn) r u
run_cmd Lean.logInfo "SOURCE_ZERO_SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.SourcePhysicalZeroMap





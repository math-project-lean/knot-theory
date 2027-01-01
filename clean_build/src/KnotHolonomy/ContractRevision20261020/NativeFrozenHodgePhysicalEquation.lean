import KnotHolonomy.ContractRevision20261020.NativeFrozenHodgeMatrix
import KnotHolonomy.ContractRevision20261020.NativeConstantFrameBianchi
import KnotHolonomy.ContractRevision20261020.NativeRealL2PhysicalMultiplication

/-! The actual frozen Hodge defect equation of the SAME localized real
coefficient functions, and its exact physical-multiplier distribution
form. Values outside the original chart are removed by the true cutoff. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter TemperedDistribution
open scoped Topology ContDiff Manifold BigOperators ENNReal SchwartzMap Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open NativeFourierRegularity

def nativeHodgeDefectHighIndex : Fin 3 → Fin 6 := ![3,4,5]
def nativeHodgeDefectLowIndex : Fin 3 → Fin 6 := ![0,1,2]

theorem nativeHodgePairMatrix_high_low {W : Type*} [AddCommGroup W] [Module ℝ W]
    (u : Fin 6 → W) (r : Fin 3) :
    nativeCoefficientMatrixAction nativeHodgePairMatrix u (nativeHodgeDefectHighIndex r) =
      u (nativeHodgeDefectLowIndex r) := by
  rw [nativeHodgePairMatrix_action]
  fin_cases r <;> rfl

/-- Compact smooth real multiplication preserves the same global L²
function, with its actual boundedness derived from compact support. -/
theorem nativeCompactSmooth_real_mul_memLp {n : ℕ}
    (c f : Model n → ℝ) (hc : ContDiff ℝ ∞ c) (hs : HasCompactSupport c)
    (hf : MemLp f 2 volume) : MemLp (fun z => c z*f z) 2 volume := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hc.continuous
  have htop : MemLp c ⊤ volume := memLp_top_of_bound hc.continuous.aestronglyMeasurable C
    (Eventually.of_forall hC)
  exact htop.mul hf

/-- A literal real coefficient equation becomes the SAME distributional
ASD defect, with actual physical multiplication on its right side. -/
theorem nativeRealL2_ASDDefect_physical_equation
    (sigma : ℝ) (f : Fin 6 → Model 4 → ℝ) (hf : ∀ j, MemLp (f j) 2 volume)
    (eps : Fin 3 → Fin 6 → Model 4 → ℝ)
    (heps : ∀ r j, ContDiff ℝ ∞ (eps r j)) (hc : ∀ r j, HasCompactSupport (eps r j))
    (hpoint : ∀ᵐ z ∂volume, ∀ r,
      f (nativeHodgeDefectHighIndex r) z + sigma*f (nativeHodgeDefectLowIndex r) z =
        ∑ j : Fin 6, eps r j z*f j z) :
    nativeFrameASDDefect (sigma : ℂ)
      (nativeAlternatingPairFamily (fun j => nativeRealL2Distribution (f j) (hf j))) =
      fun r => ∑ j : Fin 6, smulLeftCLM ℂ (fun z => (eps r j z : ℂ))
        (nativeRealL2Distribution (f j) (hf j)) := by
  funext r
  let g := f (nativeHodgeDefectHighIndex r) +
    (fun z => sigma*f (nativeHodgeDefectLowIndex r) z)
  have hg : MemLp g 2 volume :=
    (hf (nativeHodgeDefectHighIndex r)).add ((hf (nativeHodgeDefectLowIndex r)).const_mul sigma)
  have heq : g =ᵐ[volume] fun z => ∑ j : Fin 6, eps r j z*f j z := by
    filter_upwards [hpoint] with z hz
    exact hz r
  have hleft : nativeFrameASDDefect (sigma : ℂ)
      (nativeAlternatingPairFamily (fun j => nativeRealL2Distribution (f j) (hf j))) r =
        nativeRealL2Distribution g hg := by
    rw [nativeRealL2Distribution_add (f (nativeHodgeDefectHighIndex r))
      (fun z => sigma*f (nativeHodgeDefectLowIndex r) z)
      (hf (nativeHodgeDefectHighIndex r)) ((hf (nativeHodgeDefectLowIndex r)).const_mul sigma),
      nativeRealL2Distribution_const_mul sigma (f (nativeHodgeDefectLowIndex r))
        (hf (nativeHodgeDefectLowIndex r))]
    fin_cases r <;> simp [nativeFrameASDDefect,nativeAlternatingPairFamily,
      nativeHodgeDefectHighIndex,nativeHodgeDefectLowIndex,Complex.coe_smul]
  rw [hleft]
  exact nativeRealL2Distribution_finite_physical_equation (eps r) f g
    (fun j => ((hc r j).comp_left (g := Complex.ofReal) Complex.ofReal_zero).hasTemperateGrowth
      (Complex.ofRealCLM.contDiff.comp (heps r j))) hf hg
    (fun j => nativeCompactSmooth_real_mul_memLp (eps r j) (f j) (heps r j) (hc r j) (hf j)) heq

section ActualMetric
variable {K : Representative} {d : ImmersedDisk K}
  (G : Completion.Geometry d) (g : ASDGeometry.Metric G)

def nativeFrozenChartLocalizedCoefficient (q : ASDGeometry.Complement G) (z₀ : Model 4)
    (c : Model 4 → Fin 6 → ℝ) (chi : Model 4 → ℝ) (k : Fin 6) (z : Model 4) : ℝ :=
  chi z*nativeCoefficientMatrixAction
    (nativeExteriorTwoMatrix (nativeFrozenChartFrameMatrix G g q z₀)) (c z) k

/-- The a.e. defect identity is derived from the SAME original Hodge
matrix and SAME localized coefficient function. Only the cutoff's support
and its outer extension's equality to one on that support are used. -/
theorem nativeFrozenHodge_localized_pointwise_equation
    (q : ASDGeometry.Complement G) (z₀ : Model 4)
    (hz₀ : z₀ ∈ (extChartAt (𝓡 4) q).target)
    (U Q : Set (Model 4)) (hQU : Q ⊆ U)
    (c : Model 4 → Fin 6 → ℝ)
    (hASD : ∀ᵐ z ∂volume, z ∈ U →
      c z + nativeCoefficientMatrixAction (nativeChartHodgeCoefficient G g q z) (c z) = 0)
    (chi psi : Model 4 → ℝ) (hchi : tsupport chi ⊆ Q) (hpsi : ∀ z ∈ Q, psi z = 1) :
    let f := nativeFrozenChartLocalizedCoefficient G g q z₀ c chi
    let sigma := nativeScalarOrientationSign (nativeComplementOrientationCoefficient G q z₀)
    ∀ᵐ z ∂volume, ∀ r,
      f (nativeHodgeDefectHighIndex r) z + sigma*f (nativeHodgeDefectLowIndex r) z =
        ∑ j : Fin 6, (psi z*nativeFrozenHodgeDefectMatrix G g q z₀ z
          (nativeHodgeDefectHighIndex r) j)*f j z := by
  dsimp only
  filter_upwards [hASD] with z hz
  intro r
  by_cases hzc : z ∈ tsupport chi
  · let v := nativeCoefficientMatrixAction
      (nativeExteriorTwoMatrix (nativeFrozenChartFrameMatrix G g q z₀)) (c z)
    let sigma := nativeScalarOrientationSign (nativeComplementOrientationCoefficient G q z₀)
    have h := nativeFrozenHodgeDefectMatrix_equation G g q z₀ z hz₀ (c z) (hz (hQU (hchi hzc)))
    have hr := congrFun h (nativeHodgeDefectHighIndex r)
    change v (nativeHodgeDefectHighIndex r) + sigma*
      nativeCoefficientMatrixAction nativeHodgePairMatrix v (nativeHodgeDefectHighIndex r) =
        ∑ j : Fin 6, nativeFrozenHodgeDefectMatrix G g q z₀ z (nativeHodgeDefectHighIndex r) j*v j at hr
    rw [nativeHodgePairMatrix_high_low] at hr
    change chi z*v (nativeHodgeDefectHighIndex r) + sigma*(chi z*v (nativeHodgeDefectLowIndex r)) =
      ∑ j : Fin 6, (psi z*nativeFrozenHodgeDefectMatrix G g q z₀ z
        (nativeHodgeDefectHighIndex r) j)*(chi z*v j)
    calc
      _ = chi z*(v (nativeHodgeDefectHighIndex r)+sigma*v (nativeHodgeDefectLowIndex r)) := by ring
      _ = chi z*(∑ j : Fin 6, nativeFrozenHodgeDefectMatrix G g q z₀ z
        (nativeHodgeDefectHighIndex r) j*v j) := by rw [hr]
      _ = _ := by
        rw [hpsi z (hchi hzc),Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
  · simp only [nativeFrozenChartLocalizedCoefficient,image_eq_zero_of_notMem_tsupport hzc,
      zero_mul,mul_zero,add_zero,Finset.sum_const_zero]

end ActualMetric
end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

import KnotHolonomy.ContractRevision20261109.SourceCirclePowerWinding
import KnotHolonomy.ContractRevision20261109.SourcePuncturedComplexRadial
import KnotHolonomy.ContractRevision20261109.SourceNativeAngleCovering

/-! Actual radial phases and the original q_n map. The resulting based
winding character is multiplied by +n, with no cover or framing hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceNativeNormalWinding
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Topology.CircleFundamentalGroup
open SourceCirclePowerWinding SourcePuncturedComplexRadial SourceContractiblePairBoundary
open SourceActualCapNativeCoverTransition SourceNativeAngleCoverTopology SourceNativeAngleCovering

def nativePuncturedComplex : C(PuncturedNativeNormal, complexPuncturedPair.snd) where
  toFun v := ⟨normalComplexCLM v.val, actualNormalComplex_ne_zero v.property⟩
  continuous_toFun := (normalComplexCLM.continuous.comp continuous_subtype_val).subtype_mk _

def nativePhase : C(PuncturedNativeNormal, Circle) := puncturedRadial.comp nativePuncturedComplex

theorem nativePhase_coe (v : PuncturedNativeNormal) :
    (nativePhase v : ℂ) = normalComplexCLM v.val / (‖v.val‖ : ℂ) := by
  change normalComplexCLM v.val / (‖normalComplexCLM v.val‖ : ℂ) = _
  rw [show ‖normalComplexCLM v.val‖ = ‖v.val‖ from
    Complex.orthonormalBasisOneI.repr.symm.norm_map v.val]

theorem nativePhase_radialUnit (v : PuncturedNativeNormal) :
    normalComplexCLM (radialUnit v.val) = (nativePhase v : ℂ) := by
  rw [nativePhase_coe, radialUnit, map_smul]
  change ((‖v.val‖⁻¹ : ℝ) : ℂ) * normalComplexCLM v.val =
    normalComplexCLM v.val / (‖v.val‖ : ℂ)
  simp only [Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

def nativePuncturedCoverMap (n : ℕ) : C(PuncturedNativeNormal, PuncturedNativeNormal) :=
  ⟨actualPuncturedNormalCover n, actualPuncturedNormalCover_continuous n⟩

theorem nativePhase_cover (n : ℕ) (v : PuncturedNativeNormal) :
    nativePhase (actualPuncturedNormalCover n v) = nativePhase v ^ n := by
  apply Subtype.ext
  rw [nativePhase_coe]
  change normalComplexCLM (coverMap n v.val) / (‖coverMap n v.val‖ : ℂ) = _
  rw [actualAngleCover_complex, coverMap_norm, nativePhase_radialUnit]
  change ((‖v.val‖ : ℂ) * (nativePhase v : ℂ) ^ n) / (‖v.val‖ : ℂ) =
    (nativePhase v : ℂ) ^ n
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr v.property))

def nativeRelativePhase (v : PuncturedNativeNormal) : C(PuncturedNativeNormal, Circle) where
  toFun u := nativePhase u / nativePhase v
  continuous_toFun := nativePhase.continuous.div_const _

theorem nativeRelativePhase_self (v : PuncturedNativeNormal) : nativeRelativePhase v v = 1 := by
  simp [nativeRelativePhase]

theorem nativeRelativePhase_cover (n : ℕ) (v : PuncturedNativeNormal) :
    (nativeRelativePhase (actualPuncturedNormalCover n v)).comp (nativePuncturedCoverMap n) =
      (circlePower n).comp (nativeRelativePhase v) := by
  apply ContinuousMap.ext
  intro u
  change nativePhase (actualPuncturedNormalCover n u) /
    nativePhase (actualPuncturedNormalCover n v) = (nativePhase u / nativePhase v) ^ n
  rw [nativePhase_cover, nativePhase_cover, div_pow]

def nativeWinding (v : PuncturedNativeNormal) : FundamentalGroup PuncturedNativeNormal v →*
    Multiplicative ℤ :=
  circlePi1EquivInt.toMonoidHom.comp
    (FundamentalGroup.mapOfEq (nativeRelativePhase v) (nativeRelativePhase_self v))

theorem nativeRelativePhase_cover_pi1 (n : ℕ) (v : PuncturedNativeNormal)
    (g : FundamentalGroup PuncturedNativeNormal v) :
    FundamentalGroup.mapOfEq (nativeRelativePhase (actualPuncturedNormalCover n v))
      (nativeRelativePhase_self _) (FundamentalGroup.map (nativePuncturedCoverMap n) v g) =
    circlePowerPi1 n (FundamentalGroup.mapOfEq (nativeRelativePhase v) (nativeRelativePhase_self v) g) := by
  have hq := FundamentalGroup.mapOfEq_comp
    (nativeRelativePhase (actualPuncturedNormalCover n v)) (nativePuncturedCoverMap n)
    (rfl : nativePuncturedCoverMap n v = actualPuncturedNormalCover n v)
    (nativeRelativePhase_self _) g
  have hp := FundamentalGroup.mapOfEq_comp (circlePower n) (nativeRelativePhase v)
    (nativeRelativePhase_self v) (circlePower_one n) g
  rw [FundamentalGroup.mapOfEq_rfl] at hq
  exact hq.trans ((FundamentalGroup.mapOfEq_congr (nativeRelativePhase_cover n v) _ _ g).trans hp.symm)

theorem nativeWinding_cover (n : ℕ) (v : PuncturedNativeNormal)
    (g : FundamentalGroup PuncturedNativeNormal v) :
    nativeWinding (actualPuncturedNormalCover n v) (FundamentalGroup.map (nativePuncturedCoverMap n) v g) =
      nativeWinding v g ^ n := by
  change circlePi1EquivInt (FundamentalGroup.mapOfEq
    (nativeRelativePhase (actualPuncturedNormalCover n v)) (nativeRelativePhase_self _)
    (FundamentalGroup.map (nativePuncturedCoverMap n) v g)) = _
  rw [nativeRelativePhase_cover_pi1, circlePowerPi1_winding]
  rfl

theorem nativeWinding_cover_integer (n : ℕ) (v : PuncturedNativeNormal)
    (g : FundamentalGroup PuncturedNativeNormal v) :
    Multiplicative.toAdd (nativeWinding (actualPuncturedNormalCover n v)
      (FundamentalGroup.map (nativePuncturedCoverMap n) v g)) =
      (n : ℤ) * Multiplicative.toAdd (nativeWinding v g) := by
  rw [nativeWinding_cover]
  change n • Multiplicative.toAdd (nativeWinding v g) = _
  simp

#print axioms nativeRelativePhase_cover
#print axioms nativeWinding_cover_integer
end KnotHolonomy.ContractRevision20261109.SourceNativeNormalWinding

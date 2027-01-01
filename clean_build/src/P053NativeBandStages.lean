import P053E28Compact
import P053NativeLocalizedStage
import P053RellichNativeFinite

/-! Finite compact-band stages from the already proved native compact
partition. Every cutoff, carrier and density is constructed from the same
atlas and metric. Draft until the strict main-lane check passes. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxErrors 10
open Set Function
open scoped Topology ContDiff BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P053E28 GG39bNativeLocallyFinite

namespace P053.NativeBandStages
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (band : M → ℝ) (hcompact : HasCompactSupport band)

abbrev Index := CompactAtlasIndex A (tsupport band) hcompact

def chart (j : Index A band hcompact) : A.Chart :=
  (closures A (tsupport band) hcompact).chart j

def carrier (j : Index A band hcompact) : Set A.Model :=
  (compactAtlasCutoffs A (tsupport band) hcompact j).inner.carrier

def cutoff (j : Index A band hcompact) (p : M) : ℝ :=
  band p * (compactAtlasChi A (tsupport band) hcompact j p)^2

theorem cutoff_sum (p : M) : ∑ j, cutoff A band hcompact j p = band p := by
  unfold cutoff
  rw [← Finset.mul_sum]
  by_cases hp : band p = 0
  · rw [hp,zero_mul]
  · rw [compactAtlasChi_square_sum A (tsupport band) hcompact p (subset_tsupport band hp),mul_one]

theorem cutoff_support (j : Index A band hcompact) :
    tsupport (cutoff A band hcompact j) ⊆ A.projection (chart A band hcompact j) '' carrier A band hcompact j := by
  apply subset_trans _ (compactAtlasChi_support A (tsupport band) hcompact j)
  apply closure_mono
  intro p hp
  by_contra hz
  apply hp
  have hz0 : compactAtlasChi A (tsupport band) hcompact j p = 0 := not_not.mp hz
  simp only [cutoff,hz0,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]

theorem cutoff_coordinate_zero (j : Index A band hcompact) (z : A.Model)
    (hz : z ∈ A.domain (chart A band hcompact j)) (hnot : z ∉ carrier A band hcompact j) :
    cutoff A band hcompact j (A.projection (chart A band hcompact j) z) = 0 := by
  have hzero : compactAtlasNativeChi A (tsupport band) hcompact j z = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hnot (compactAtlasNativeChi_support A (tsupport band) hcompact j h)
  rw [compactAtlasNativeChi_readback A (tsupport band) hcompact j z hz] at hzero
  simp only [cutoff,chart,hzero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]

variable (hLift : NativeLiftComplete A)
  (hband : ∀ i, ContDiffOn ℝ ∞ (fun z => band (A.projection i z)) (A.domain i))

include hLift hband in
theorem cutoff_smooth (j : Index A band hcompact) (i : A.Chart) :
    ContDiffOn ℝ ∞ (fun z => cutoff A band hcompact j (A.projection i z)) (A.domain i) :=
  (hband i).mul ((compactAtlasChi_smooth A (tsupport band) hcompact hLift j i).pow 2)

variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] (B : NativeAdjointData A V)
  (g : NativeMetricData A) (q : ℕ) (Rq : NativeOrderedTensorData A V B q)

/-- Coordinates are produced from the same original native colour frame. -/
def rank (i : A.Chart) : ℕ := Module.finrank ℝ (NativeOrdered A.dimension q (V i))

def coordinates (i : A.Chart) :
    NativeOrdered A.dimension q (V i) ≃L[ℝ] NativeE (rank (V := V) A q i) := by
  letI : FiniteDimensional ℝ (NativeOrdered A.dimension q (V i)) :=
    P038.TensorCoordinates.tensorFinite (Geometry.GG37.nativeColour A V B i).toContinuousLinearEquiv
  exact (Module.finBasis ℝ (NativeOrdered A.dimension q (V i))).equivFun.toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin (rank (V := V) A q i)) ℝ).symm

variable (scale : ℝ) (hscale : 0 < scale)

/-- The local density retains the actual physical normalization scale,
the original metric Gram and the one chart-order factor in localJetPairing. -/
def patch (j : Index A band hcompact) : P053.RellichNativeFinite.Patch B where
  chart := chart A band hcompact j
  degree := q
  rank := rank (V := V) A q (chart A band hcompact j)
  transport := Rq
  compactSet := carrier A band hcompact j
  isCompact := (compactAtlasCutoffs A (tsupport band) hcompact j).inner.compact_carrier
  subset_domain := (compactAtlasCutoffs A (tsupport band) hcompact j).inner.carrier_subset
  coordinates := coordinates A B q (chart A band hcompact j)
  cutoff := (compactAtlasCutoffs A (tsupport band) hcompact j).outer.value
  density := fun z => scale * I06956.metricDensity g (chart A band hcompact j) z
  cutoff_continuous := (compactAtlasCutoffs A (tsupport band) hcompact j).outer.smooth.continuous
  cutoff_compact := (compactAtlasCutoffs A (tsupport band) hcompact j).outer.compact_carrier.of_isClosed_subset
    isClosed_closure (compactAtlasCutoffs A (tsupport band) hcompact j).outer.support_subset
  cutoff_domain := (compactAtlasCutoffs A (tsupport band) hcompact j).outer.support_subset.trans
    (compactAtlasCutoffs A (tsupport band) hcompact j).outer.carrier_subset
  cutoff_nonneg := fun z => ((compactAtlasCutoffs A (tsupport band) hcompact j).outer.range z).1
  density_continuous := continuousOn_const.mul
    (I06956.metricDensity_smooth g (chart A band hcompact j)).continuousOn
  density_pos := fun z hz => mul_pos hscale
    (I06956.metricDensity_positive g (chart A band hcompact j) z hz)
  cutoff_one := fun z hz => (compactAtlasCutoffs A (tsupport band) hcompact j).outer.one z
    ((compactAtlasCutoffs A (tsupport band) hcompact j).outer.contains
      ((compactAtlasCutoffs A (tsupport band) hcompact j).middle.plateau_subset
        ((compactAtlasCutoffs A (tsupport band) hcompact j).middle.contains hz)))

local notation "Core" => NativeCompactCore.Core A
  (fun i => NativeOrdered A.dimension q (V i)) Rq.toNativeLinearTransport

/-- Literal localization, with the same cutoff multiplied exactly once. -/
def localCore : Core →ₗ[ℝ] (j : Index A band hcompact) →
    P053.RellichNativeFinite.Stage (patch A band hcompact B g q Rq scale hscale j) :=
  LinearMap.pi (fun j => NativeLocalizedStage.localize Rq
    (chart A band hcompact j) (carrier A band hcompact j) (cutoff A band hcompact j)
    (cutoff_smooth A band hcompact hLift hband j)
    (cutoff_coordinate_zero A band hcompact j) (cutoff_support A band hcompact j))

def reconstructCore : ((j : Index A band hcompact) →
    P053.RellichNativeFinite.Stage (patch A band hcompact B g q Rq scale hscale j)) →ₗ[ℝ] Core :=
  NativeLocalizedStage.reconstruct Rq (chart A band hcompact) (carrier A band hcompact)

theorem reconstruct_localCore (s : Core) :
    reconstructCore A band hcompact B g q Rq scale hscale (localCore A band hcompact hLift hband B g q Rq scale hscale s) =
      nativeScalar A (fun i => NativeOrdered A.dimension q (V i)) Rq.toNativeLinearTransport band hband s :=
  NativeLocalizedStage.reconstruct_localize Rq (chart A band hcompact) (carrier A band hcompact)
    (cutoff A band hcompact) (cutoff_smooth A band hcompact hLift hband)
    (cutoff_coordinate_zero A band hcompact) (cutoff_support A band hcompact)
    band hband (cutoff_sum A band hcompact) s

#print axioms cutoff_sum
#print axioms patch
#print axioms reconstruct_localCore
end P053.NativeBandStages
end

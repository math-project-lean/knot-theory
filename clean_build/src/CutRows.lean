import P053E28Compact
import FrameEmbedding
noncomputable section
open Set Filter Function Topology MeasureTheory
open scoped Topology ContDiff BigOperators
namespace Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306 P053E28 GG39bNativeLocallyFinite

set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8900
set_option linter.unusedSectionVars false

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] (A : NativeAtlasData M)
local notation "K" => (univ : Set M)
local notation "hK" => (isCompact_univ : IsCompact (K))
local notation "ξ" => CompactAtlasIndex A K hK
local notation "i" a:arg => (closures A K hK).chart a
local notation "χ" a:arg => compactAtlasNativeChi A K hK a

abbrev Label := ↥(ξ)

def patch (a : Label A) := i a

def factor (a : Label A) : A.Model → ℝ := χ a

theorem factor_support (a : Label A) : tsupport (factor A a) ⊆ A.domain (patch A a) :=
  (compactAtlasNativeChi_support A K hK a).trans (compactAtlasCutoffs A K hK a).inner.carrier_subset

theorem factor_compact (a : Label A) : HasCompactSupport (factor A a) :=
  compactAtlasNativeChi_compact A K hK a

theorem factor_smooth (L : NativeAtlasLaws A) (a : Label A) :
    ContDiff ℝ ∞ (factor A a) :=
  compactAtlasNativeChi_smooth A K hK L.lift_complete a

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
def cut (a : Label A) (v : A.Model → F) (z : A.Model) : F :=
  factor A a z • v z

theorem cut_support (a : Label A) (v : A.Model → F) :
    tsupport (cut A a v) ⊆ tsupport (factor A a) :=
  tsupport_smul_subset_left _ _

theorem cut_compact (a : Label A) (v : A.Model → F) : HasCompactSupport (cut A a v) :=
  (factor_compact A a).of_isClosed_subset isClosed_closure (cut_support A a v)

theorem cut_zero (a : Label A) (v : A.Model → F) (z : A.Model)
    (hz : z ∉ A.domain (patch A a)) : cut A a v z = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hz (factor_support A a (cut_support A a v h)))

theorem cut_smooth (L : NativeAtlasLaws A) (a : Label A) (v : A.Model → F)
    (hv : ContDiffOn ℝ ∞ v (A.domain (patch A a))) :
    ContDiff ℝ ∞ (cut A a v) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ A.domain (patch A a)
  · exact (factor_smooth A L a).contDiffAt.smul
      (hv.contDiffAt ((A.domain_open _).mem_nhds hz))
  exact (contDiffAt_const (c:=(0:F))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (factor_support A a (cut_support A a v h))))

theorem cut_mem (L : NativeAtlasLaws A) (a : Label A) (v : A.Model → F)
    (hv : ContDiffOn ℝ ∞ v (A.domain (patch A a))) :
    MemLp (cut A a v) 2 volume :=
  (cut_smooth A L a v hv).continuous.memLp_of_hasCompactSupport (cut_compact A a v)

theorem cut_norm (a : Label A) (v : A.Model → F) (g : A.Model → ℝ)
    (hv : ∀ z ∈ A.domain (patch A a), ‖v z‖ ^ 2 = g z) :
    (∫ z, ‖cut A a v z‖ ^ 2) = ∫ z in A.domain (patch A a), factor A a z ^ 2 * g z := by
  have h : ∀ z ∉ A.domain (patch A a), ‖cut A a v z‖ ^ 2 = 0 := by
    intro z hz
    rw [cut_zero A a v z hz,norm_zero]; norm_num
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h]
  refine setIntegral_congr_fun (A.domain_open _).measurableSet ?_
  intro z hz
  change ‖factor A a z • v z‖ ^ 2 = factor A a z ^ 2 * g z
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hv z hz]

#print axioms Label
#print axioms patch
#print axioms factor
#print axioms factor_support
#print axioms factor_compact
#print axioms factor_smooth
#print axioms cut
#print axioms cut_support
#print axioms cut_compact
#print axioms cut_zero
#print axioms cut_smooth
#print axioms cut_mem
#print axioms cut_norm
end Knot036.Chart
end

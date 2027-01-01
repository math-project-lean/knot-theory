import P053RellichNativeOrdered
import P053RellichCoreAssembly

/-! Finite synthesis uses the actual native compact-chart operators proved
in P053RellichNativeOrdered. Compactness is not an input to this receiver. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxErrors 100
open Set Function MeasureTheory Filter
open scoped ContDiff Topology BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeSobolevCompletion NativeFiniteJets NativeEuclideanL2
open P038.LocalizedCompletion
namespace P053.RellichNativeFinite
universe u v w x
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V)

/- Every patch retains its original tensor degree, chart, compact set,
cutoff and strictly positive physical density. -/
structure Patch where
  chart : A.Chart
  degree : ℕ
  rank : ℕ
  transport : NativeOrderedTensorData A V B degree
  compactSet : Set A.Model
  isCompact : IsCompact compactSet
  subset_domain : compactSet ⊆ A.domain chart
  coordinates : NativeOrdered A.dimension degree (V chart) ≃L[ℝ] NativeE rank
  cutoff : A.Model → ℝ
  density : A.Model → ℝ
  cutoff_continuous : Continuous cutoff
  cutoff_compact : HasCompactSupport cutoff
  cutoff_domain : tsupport cutoff ⊆ A.domain chart
  cutoff_nonneg : ∀ z, 0 ≤ cutoff z
  density_continuous : ContinuousOn density (A.domain chart)
  density_pos : ∀ z ∈ A.domain chart, 0 < density z
  cutoff_one : ∀ z ∈ compactSet, cutoff z = 1

variable {B} (p : Patch B)
instance patchCoreAdd : AddCommGroup
    (NativeCompactCore.Core A (fun j => NativeOrdered A.dimension p.degree (V j))
      p.transport.toNativeLinearTransport) := by
  letI (j : A.Chart) : AddCommGroup (NativeOrdered A.dimension p.degree (V j)) :=
    (inferInstance : NormedAddCommGroup (NativeOrdered A.dimension p.degree (V j))).toAddCommGroup
  exact Submodule.addCommGroup _
abbrev Stage := P038.RawChartCore.Stage p.transport p.chart p.compactSet
instance patchStageAdd : AddCommGroup (Stage p) := Submodule.addCommGroup _
instance patchStageModule : Module ℝ (Stage p) := inferInstance

variable (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))

def insertion (m : ℕ) :=
  P038.RawChartNorms.physicalInsertion B C hC hΓ g p.chart p.degree m
    p.transport p.compactSet p.cutoff p.density p.cutoff_continuous p.cutoff_compact
    p.cutoff_domain p.cutoff_nonneg p.density_continuous p.density_pos

abbrev Space (m : ℕ) := closedStage (insertion p C g hC hΓ m)

def drop (m : ℕ) : Space p C g hC hΓ (m+1) →L[ℝ] Space p C g hC hΓ m :=
  RellichNativeOrdered.drop B C hC hΓ g p.chart p.degree p.transport p.compactSet
    p.cutoff p.density p.cutoff_continuous p.cutoff_compact p.cutoff_domain
    p.cutoff_nonneg p.density_continuous p.density_pos m

theorem drop_core (m : ℕ) (a : Stage p) :
    drop p C g hC hΓ m (stageInsertion (insertion p C g hC hΓ (m+1)) a) =
      stageInsertion (insertion p C g hC hΓ m) a :=
  RellichNativeOrdered.drop_core B C hC hΓ g p.chart p.degree p.transport p.compactSet
    p.cutoff p.density p.cutoff_continuous p.cutoff_compact p.cutoff_domain
    p.cutoff_nonneg p.density_continuous p.density_pos m a

theorem drop_compact (m : ℕ) : IsCompactOperator (drop p C g hC hΓ m) :=
  RellichNativeOrdered.drop_compact B C hC hΓ g p.chart p.degree p.rank p.transport
    p.compactSet p.isCompact p.subset_domain p.coordinates p.cutoff p.density
    p.cutoff_continuous p.cutoff_compact p.cutoff_domain p.cutoff_nonneg
    p.density_continuous p.density_pos p.cutoff_one m

section Receiver
variable {ι : Type w} [Fintype ι] (patch : ι → Patch B)
  {W : Type x} [AddCommGroup W] [Module ℝ W]
  (F0 F1 : PreInnerProductSpace.Core ℝ W) (m : ℕ)
  (L : completedCore F1 →L[ℝ] (j : ι) → Space (patch j) C g hC hΓ (m+1))
  (R : ((j : ι) → Space (patch j) C g hC hΓ m) →L[ℝ] completedCore F0)

/- The original I12/I13 localization and reconstruction are supplied as
bounded maps on the same completions. Every local compact map is constructed. -/
def assembled : completedCore F1 →L[ℝ] completedCore F0 :=
  RellichCoreAssembly.assembled F0 F1
    (fun j => insertion (patch j) C g hC hΓ m)
    (fun j => insertion (patch j) C g hC hΓ (m+1))
    (fun j => drop (patch j) C g hC hΓ m) L R

theorem assembled_compact : IsCompactOperator (assembled C g hC hΓ patch F0 F1 m L R) :=
  RellichCoreAssembly.assembled_compact F0 F1
    (fun j => insertion (patch j) C g hC hΓ m)
    (fun j => insertion (patch j) C g hC hΓ (m+1))
    (fun j => drop (patch j) C g hC hΓ m) L R
    (fun j => drop_compact (patch j) C g hC hΓ m)

variable (localCore : W →ₗ[ℝ] (j : ι) → Stage (patch j))
  (reconstructCore : ((j : ι) → Stage (patch j)) →ₗ[ℝ] W)
  (hL : ∀ a, L (coreInsertion F1 a) = fun j =>
    stageInsertion (insertion (patch j) C g hC hΓ (m+1)) (localCore a j))
  (hR : ∀ a : (j : ι) → Stage (patch j),
    R (fun j => stageInsertion (insertion (patch j) C g hC hΓ m) (a j)) =
      coreInsertion F0 (reconstructCore a))

include hL hR in
theorem assembled_core (a : W) :
    assembled C g hC hΓ patch F0 F1 m L R (coreInsertion F1 a) =
      coreInsertion F0 (reconstructCore (localCore a)) :=
  RellichCoreAssembly.assembled_core F0 F1
    (fun j => insertion (patch j) C g hC hΓ m)
    (fun j => insertion (patch j) C g hC hΓ (m+1))
    (fun j => drop (patch j) C g hC hΓ m) L R localCore reconstructCore
    (fun j => drop_core (patch j) C g hC hΓ m) hL hR a

include hL hR in
theorem equals_original_inclusion (I : completedCore F1 →L[ℝ] completedCore F0)
    (hI : ∀ a, I (coreInsertion F1 a) = coreInsertion F0 a)
    (hpartition : ∀ a, reconstructCore (localCore a) = a) :
    assembled C g hC hΓ patch F0 F1 m L R = I :=
  RellichCoreAssembly.equals_original_inclusion F0 F1
    (fun j => insertion (patch j) C g hC hΓ m)
    (fun j => insertion (patch j) C g hC hΓ (m+1))
    (fun j => drop (patch j) C g hC hΓ m) L R
    localCore reconstructCore (fun j => drop_core (patch j) C g hC hΓ m) hL hR I hI hpartition

/- The dense original core fixes the whole completed compact-band map,
even when reconstruction uses an invariant projection on other packets. -/
include hL hR in
theorem equals_original_band (band : W →ₗ[ℝ] W)
    (I : completedCore F1 →L[ℝ] completedCore F0)
    (hI : ∀ a, I (coreInsertion F1 a) = coreInsertion F0 (band a))
    (hpartition : ∀ a, reconstructCore (localCore a) = band a) :
    assembled C g hC hΓ patch F0 F1 m L R = I := by
  apply DFunLike.coe_injective
  exact (coreInsertion_denseRange F1).equalizer
    (assembled C g hC hΓ patch F0 F1 m L R).continuous I.continuous (by
      funext a
      simp only [Function.comp_apply]
      rw [assembled_core C g hC hΓ patch F0 F1 m L R localCore reconstructCore hL hR,
        hpartition,hI])

theorem compact_unit_ball :
    IsCompact (closure ((assembled C g hC hΓ patch F0 F1 m L R) '' Metric.closedBall 0 1)) :=
  RellichCoreAssembly.compact_closed_ball F0 F1
    (fun j => insertion (patch j) C g hC hΓ m)
    (fun j => insertion (patch j) C g hC hΓ (m+1))
    (fun j => drop (patch j) C g hC hΓ m) L R
    (fun j => drop_compact (patch j) C g hC hΓ m) 1

theorem bounded_sequence (u : ℕ → completedCore F1) (r : ℝ) (hu : ∀ n, ‖u n‖ ≤ r) :
    ∃ v : completedCore F0, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => assembled C g hC hΓ patch F0 F1 m L R (u (φ n))) atTop (𝓝 v) :=
  RellichCoreAssembly.subsequence F0 F1
    (fun j => insertion (patch j) C g hC hΓ m)
    (fun j => insertion (patch j) C g hC hΓ (m+1))
    (fun j => drop (patch j) C g hC hΓ m) L R
    (fun j => drop_compact (patch j) C g hC hΓ m) u r hu

theorem projected_compact (P : completedCore F0 →L[ℝ] completedCore F0) :
    IsCompactOperator (P.comp (assembled C g hC hΓ patch F0 F1 m L R)) :=
  (assembled_compact C g hC hΓ patch F0 F1 m L R).clm_comp P

end Receiver
end P053.RellichNativeFinite


/-! Finite physical Hilbert direct sums retain their ℓ² norm. These lemmas
only assemble already constructed compact local maps and a bounded genuine
target projection; no whole-end compact embedding is asserted. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxErrors 100
open Set Filter
open scoped Topology BigOperators
namespace P053.RellichPhysicalProducts
universe u v w x
variable {ι : Type u} [Fintype ι]
  {H1 : ι → Type v} [∀ i, NormedAddCommGroup (H1 i)] [∀ i, NormedSpace ℝ (H1 i)]
  {H0 : ι → Type w} [∀ i, NormedAddCommGroup (H0 i)] [∀ i, NormedSpace ℝ (H0 i)]
  (D : ∀ i, H1 i →L[ℝ] H0 i)

def physicalSum : PiLp 2 H1 →L[ℝ] PiLp 2 H0 :=
  (PiLp.continuousLinearEquiv 2 ℝ H0).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (D i).comp (PiLp.proj (𝕜:=ℝ) 2 H1 i))

@[simp] theorem physicalSum_apply (a : PiLp 2 H1) (i : ι) :
    physicalSum D a i = D i (a i) := rfl

theorem physicalSum_compact (hD : ∀ i, IsCompactOperator (D i)) :
    IsCompactOperator (physicalSum D) := by
  apply IsCompactOperator.clm_comp _ (PiLp.continuousLinearEquiv 2 ℝ H0).symm.toContinuousLinearMap
  apply P038.RellichCompactTransport.compact_pi
  intro i
  exact (hD i).comp_clm (PiLp.proj (𝕜:=ℝ) 2 H1 i)

theorem projected_compact {T : Type x} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (hD : ∀ i, IsCompactOperator (D i)) (P : PiLp 2 H0 →L[ℝ] T) :
    IsCompactOperator (P.comp (physicalSum D)) :=
  (physicalSum_compact D hD).clm_comp P

theorem compact_unit_ball (hD : ∀ i, IsCompactOperator (D i)) :
    IsCompact (closure ((physicalSum D) '' Metric.closedBall 0 1)) :=
  (physicalSum_compact D hD).isCompact_closure_image_closedBall
    (f := (physicalSum D).toLinearMap) 1

theorem projected_sequence {T : Type x} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (hD : ∀ i, IsCompactOperator (D i)) (P : PiLp 2 H0 →L[ℝ] T)
    (a : ℕ → PiLp 2 H1) (r : ℝ) (ha : ∀ k, ‖a k‖ ≤ r) :
    ∃ b : T, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => P (physicalSum D (a (φ k)))) atTop (𝓝 b) := by
  have hc := (projected_compact D hD P).isCompact_closure_image_closedBall
    (f := (P.comp (physicalSum D)).toLinearMap) r
  have hm (k : ℕ) : P (physicalSum D (a k)) ∈
      closure ((P.comp (physicalSum D)) '' Metric.closedBall 0 r) :=
    subset_closure ⟨a k,by simpa only [Metric.mem_closedBall,dist_zero_right] using ha k,rfl⟩
  obtain ⟨b,_hb,φ,hφ,ht⟩ := hc.isSeqCompact hm
  exact ⟨b,φ,hφ,ht⟩

end P053.RellichPhysicalProducts

/-! The full invariant source core is a submodule of the actual native
one-form core. The original I02/I03/I10/I13 outputs enter through literal
physical norm and core-map readbacks. Compactness is constructed below. -/
namespace P053.RellichNativeSource
open NativeFiniteJets NativeSobolevCompletion NativeEuclideanL2
open P038.LocalizedCompletion P053.RellichNativeFinite
universe u v w
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (R1 : NativeOrderedTensorData A V B 1)

local instance nativeSourceAdd : AddCommGroup
    (NativeCompactCore.Core A (fun i => NativeOrdered A.dimension 1 (V i))
      R1.toNativeLinearTransport) := by
  letI (i : A.Chart) : AddCommGroup (NativeOrdered A.dimension 1 (V i)) :=
    (inferInstance : NormedAddCommGroup (NativeOrdered A.dimension 1 (V i))).toAddCommGroup
  exact Submodule.addCommGroup _

variable (Γ : Submodule ℝ
  (NativeCompactCore.Core A (fun i => NativeOrdered A.dimension 1 (V i))
    R1.toNativeLinearTransport))

abbrev FullCore := Γ
local instance fullCoreAdd : AddCommGroup (FullCore B R1 Γ) := Submodule.addCommGroup _
local instance fullCoreModule : Module ℝ (FullCore B R1 Γ) := inferInstance

variable (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hC : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))

def rawDensity (i : A.Chart) (z : A.Model) : ℝ :=
  Real.sqrt (Matrix.det (fun a b : Fin A.dimension =>
    g.tensor i z (EuclideanSpace.basisFun (Fin A.dimension) ℝ a)
      (EuclideanSpace.basisFun (Fin A.dimension) ℝ b)))

structure PhysicalNorm where
  weight : M → ℝ
  weight_positive : ∀ p, 0 < weight p
  weightCore : FullCore B R1 Γ →ₗ[ℝ] FullCore B R1 Γ
  weight_readback : ∀ a i z,
    (weightCore a).val.val i z = weight (A.projection i z) • a.val.val i z
  globalCutoff : A.Chart → M → ℝ
  cutoff : A.Chart → A.Model → ℝ
  cutoff_readback : ∀ i z, cutoff i z = globalCutoff i (A.projection i z)
  cutoff_partition : ∀ p, ∑' i : A.Chart, (globalCutoff i p)^2 = 1
  form : ℕ → PreInnerProductSpace.Core ℝ (FullCore B R1 Γ)
  physical_inner : ∀ m a b,
    (form m).inner a b = ∑' i : A.Chart,
      localJetPairing C g m i (fun z => (cutoff i z)^2)
        (rawDensity g i) volume (weightCore a).val (weightCore b).val

variable (N : PhysicalNorm B R1 Γ C g) (m : ℕ)
  {ι : Type w} [Fintype ι] (patch : ι → Patch B)

structure ReceivingMaps where
  degree_eq : ∀ j, (patch j).degree = 1
  localCutoff : ι → M → ℝ
  reconstructCutoff : ι → M → ℝ
  localCore : FullCore B R1 Γ →ₗ[ℝ] (j : ι) → Stage (patch j)
  reconstructCore : ((j : ι) → Stage (patch j)) →ₗ[ℝ] FullCore B R1 Γ
  literalLocalization : ∀ a j i z,
    (localCore a j).val.val i z = localCutoff j (A.projection i z) •
      cast (congrArg (fun q => NativeOrdered A.dimension q (V i)) (degree_eq j).symm)
        ((N.weightCore a).val.val i z)
  /- The original reconstruction includes finite invariant projections on
  arbitrary ambient packets. Its literal sum is required on the actual
  physical localization image, where those projections fix the field. -/
  literalReconstruction : ∀ a : FullCore B R1 Γ, ∀ i z,
    (reconstructCore (localCore a)).val.val i z = (N.weight (A.projection i z))⁻¹ •
      ∑ j : ι, reconstructCutoff j (A.projection i z) •
        cast (congrArg (fun q => NativeOrdered A.dimension q (V i)) (degree_eq j))
          ((localCore a j).val.val i z)
  band : M → ℝ
  band_compact : HasCompactSupport band
  bandCut : FullCore B R1 Γ →ₗ[ℝ] FullCore B R1 Γ
  band_readback : ∀ a i z,
    (bandCut a).val.val i z = band (A.projection i z) • a.val.val i z
  core_partition : ∀ a, reconstructCore (localCore a) = bandCut a
  localization : completedCore (N.form (m+1)) →L[ℝ]
    (j : ι) → Space (patch j) C g hC hΓ (m+1)
  reconstruction : ((j : ι) → Space (patch j) C g hC hΓ m) →L[ℝ]
    completedCore (N.form m)
  localization_core : ∀ a, localization (coreInsertion (N.form (m+1)) a) =
    fun j => stageInsertion (insertion (patch j) C g hC hΓ (m+1)) (localCore a j)
  reconstruction_core : ∀ a : (j : ι) → Stage (patch j),
    reconstruction (fun j => stageInsertion (insertion (patch j) C g hC hΓ m) (a j)) =
      coreInsertion (N.form m) (reconstructCore a)

variable (maps : ReceivingMaps B R1 Γ C g hC hΓ N m patch)

def compactBand : completedCore (N.form (m+1)) →L[ℝ] completedCore (N.form m) :=
  RellichNativeFinite.assembled C g hC hΓ patch (N.form m) (N.form (m+1)) m
    maps.localization maps.reconstruction

theorem compactBand_compact : IsCompactOperator
    (compactBand B R1 Γ C g hC hΓ N m patch maps) :=
  RellichNativeFinite.assembled_compact C g hC hΓ patch (N.form m) (N.form (m+1)) m
    maps.localization maps.reconstruction

theorem compactBand_core (a : FullCore B R1 Γ) :
    compactBand B R1 Γ C g hC hΓ N m patch maps (coreInsertion (N.form (m+1)) a) =
      coreInsertion (N.form m) (maps.bandCut a) := by
  rw [compactBand,RellichNativeFinite.assembled_core C g hC hΓ patch
    (N.form m) (N.form (m+1)) m maps.localization maps.reconstruction
    maps.localCore maps.reconstructCore maps.localization_core maps.reconstruction_core,
    maps.core_partition]

/- Equality with the original I13 band map is proved on the unchanged
physical dense core; its compactness is not assumed. -/
theorem compactBand_eq_original
    (I : completedCore (N.form (m+1)) →L[ℝ] completedCore (N.form m))
    (hI : ∀ a, I (coreInsertion (N.form (m+1)) a) =
      coreInsertion (N.form m) (maps.bandCut a)) :
    compactBand B R1 Γ C g hC hΓ N m patch maps = I :=
  RellichNativeFinite.equals_original_band C g hC hΓ patch (N.form m) (N.form (m+1)) m
    maps.localization maps.reconstruction maps.localCore maps.reconstructCore
    maps.localization_core maps.reconstruction_core maps.bandCut I hI maps.core_partition

/- The D07 receiver supplies I10's original inclusion. The finite native
patch operator is proved equal to that inclusion on the unchanged dense
full invariant core. The compactness conclusion is therefore for that
original physical H1-to-L2 map on the compact theta object. -/
theorem D07_actual_inclusion_compact [CompactSpace M]
    (maps0 : ReceivingMaps B R1 Γ C g hC hΓ N 0 patch)
    (_weight_one : N.weight = fun _ => 1)
    (whole : ∀ a, maps0.bandCut a = a)
    (I10 : completedCore (N.form 1) →L[ℝ] completedCore (N.form 0))
    (I10_core : ∀ a, I10 (coreInsertion (N.form 1) a) = coreInsertion (N.form 0) a) :
    IsCompactOperator I10 := by
  have he := RellichNativeFinite.equals_original_inclusion C g hC hΓ patch
    (N.form 0) (N.form 1) 0 maps0.localization maps0.reconstruction
    maps0.localCore maps0.reconstructCore maps0.localization_core maps0.reconstruction_core
    I10 I10_core (fun a => (maps0.core_partition a).trans (whole a))
  rw [← he]
  exact RellichNativeFinite.assembled_compact C g hC hΓ patch
    (N.form 0) (N.form 1) 0 maps0.localization maps0.reconstruction

theorem compactBand_unit_ball : IsCompact (closure
    ((compactBand B R1 Γ C g hC hΓ N m patch maps) '' Metric.closedBall 0 1)) :=
  (compactBand_compact B R1 Γ C g hC hΓ N m patch maps).isCompact_closure_image_closedBall
    (f := (compactBand B R1 Γ C g hC hΓ N m patch maps).toLinearMap) 1

end P053.RellichNativeSource

namespace P053.RellichNativeTarget
open NativeFiniteJets NativeTargetJets NativeSobolevCompletion
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2)
  (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)

local instance scalarCoreAdd : AddCommGroup
    (NativeCompactCore.Core A (fun i => NativeOrdered A.dimension 0 (V i))
      R0.toNativeLinearTransport) := by
  letI (i : A.Chart) : AddCommGroup (NativeOrdered A.dimension 0 (V i)) :=
    (inferInstance : NormedAddCommGroup (NativeOrdered A.dimension 0 (V i))).toAddCommGroup
  exact Submodule.addCommGroup _
local instance alternatingCoreAdd : AddCommGroup
    (NativeCompactCore.Core A (fun i => NativeAlternating A.dimension 2 (V i))
      Ra.toNativeLinearTransport) := by
  letI (i : A.Chart) : AddCommGroup (NativeAlternating A.dimension 2 (V i)) :=
    (inferInstance : NormedAddCommGroup (NativeAlternating A.dimension 2 (V i))).toAddCommGroup
  exact Submodule.addCommGroup _
local instance orderedTwoCoreAdd : AddCommGroup
    (NativeCompactCore.Core A (fun i => NativeOrdered A.dimension 2 (V i))
      R2.toNativeLinearTransport) := by
  letI (i : A.Chart) : AddCommGroup (NativeOrdered A.dimension 2 (V i)) :=
    (inferInstance : NormedAddCommGroup (NativeOrdered A.dimension 2 (V i))).toAddCommGroup
  exact Submodule.addCommGroup _
local instance selfDualCoreAdd : AddCommGroup (ActualNativeCores.selfDualSubmodule A V B Ra H) :=
  Submodule.addCommGroup _
local instance targetCoreAdd : AddCommGroup (ActualNativeCores.Target A V B Ra H R0) :=
  inferInstance

variable (Γ : Submodule ℝ (ActualNativeCores.Target A V B Ra H R0))
abbrev FullCore := Γ
local instance fullCoreAdd : AddCommGroup (FullCore B R0 Ra H Γ) := Submodule.addCommGroup _
local instance fullCoreModule : Module ℝ (FullCore B R0 Ra H Γ) := inferInstance

variable (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)

/- The target is restricted to the original scalar/self-dual core before
completion. The exact exterior coefficient 1/2 is retained on every jet. -/
structure PhysicalNorm where
  weight : M → ℝ
  weight_positive : ∀ p, 0 < weight p
  weightCore : FullCore B R0 Ra H Γ →ₗ[ℝ] FullCore B R0 Ra H Γ
  scalar_readback : ∀ a i z,
    (weightCore a).val.1.val i z = weight (A.projection i z) • a.val.1.val i z
  form_readback : ∀ a i z,
    (weightCore a).val.2.val.val i z = weight (A.projection i z) • a.val.2.val.val i z
  globalCutoff : A.Chart → M → ℝ
  cutoff : A.Chart → A.Model → ℝ
  cutoff_readback : ∀ i z, cutoff i z = globalCutoff i (A.projection i z)
  cutoff_partition : ∀ p, ∑' i : A.Chart, (globalCutoff i p)^2 = 1
  form : ℕ → PreInnerProductSpace.Core ℝ (FullCore B R0 Ra H Γ)
  physical_inner : ∀ m a b,
    (form m).inner a b = ∑' i : A.Chart,
      (localJetPairing C g m i (fun z => (cutoff i z)^2)
        (RellichNativeSource.rawDensity g i) volume (weightCore a).val.1 (weightCore b).val.1 +
      (1/2 : ℝ) * localJetPairing C g m i (fun z => (cutoff i z)^2)
        (RellichNativeSource.rawDensity g i) volume
        (alternatingCoreToOrdered Ra R2 (weightCore a).val.2.val)
        (alternatingCoreToOrdered Ra R2 (weightCore b).val.2.val))
end P053.RellichNativeTarget

namespace P053.RellichSixPieces
open NativeFiniteJets NativeSobolevCompletion P053.RellichNativeFinite
universe u v w

/- These are the six original N12 channels. The external geometry output
chooses their actual native carriers; neither cap is identified with the
retained carrier or with a cylinder. -/
inductive Piece
  | retained
  | incomingCap
  | outgoingCap
  | closedTheta
  | incomingCylinder
  | outgoingCylinder
  deriving DecidableEq, Fintype

variable {X : Piece → Type u} [∀ p, TopologicalSpace (X p)] [∀ p, T2Space (X p)]
  (A : ∀ p, NativeAtlasData (X p)) (V : ∀ p, (A p).Chart → Type v)
  [∀ p i, NormedAddCommGroup (V p i)] [∀ p i, InnerProductSpace ℝ (V p i)]
  (B : ∀ p, NativeAdjointData (A p) (V p))
  (R1 : ∀ p, NativeOrderedTensorData (A p) (V p) (B p) 1)
  (R0 : ∀ p, NativeOrderedTensorData (A p) (V p) (B p) 0)
  (Ra : ∀ p, NativeAlternatingTensorData (A p) (V p) (B p) 2)
  (R2 : ∀ p, NativeOrderedTensorData (A p) (V p) (B p) 2)
  (H : ∀ p, NativeHodgeTwoData (A p) (V p))

local instance sourceAdd (p : Piece) : AddCommGroup
    (NativeCompactCore.Core (A p) (fun i => NativeOrdered (A p).dimension 1 (V p i))
      (R1 p).toNativeLinearTransport) :=
  RellichNativeSource.nativeSourceAdd (B p) (R1 p)
local instance targetAdd (p : Piece) : AddCommGroup
    (ActualNativeCores.Target (A p) (V p) (B p) (Ra p) (H p) (R0 p)) :=
  RellichNativeTarget.targetCoreAdd (B p) (R0 p) (Ra p) (H p)

variable
  (ΓS : ∀ p, Submodule ℝ
    (NativeCompactCore.Core (A p) (fun i => NativeOrdered (A p).dimension 1 (V p i))
      (R1 p).toNativeLinearTransport))
  (ΓT : ∀ p, Submodule ℝ
    (ActualNativeCores.Target (A p) (V p) (B p) (Ra p) (H p) (R0 p)))
  (C : ∀ p, LocalConnectionCoefficients (A p) (V p))
  (g : ∀ p, NativeMetricData (A p))
  (hC : ∀ p i, ContDiffOn ℝ ∞ ((C p).coefficient i) ((A p).domain i))
  (hΓ : ∀ p i, ContDiffOn ℝ ∞ ((C p).christoffel i) ((A p).domain i))
  (NS : ∀ p, RellichNativeSource.PhysicalNorm (B p) (R1 p) (ΓS p) (C p) (g p))
  (NT : ∀ p, RellichNativeTarget.PhysicalNorm
    (B p) (R0 p) (Ra p) (R2 p) (H p) (ΓT p) (C p) (g p))
  (m : ℕ) {κ : Piece → Type w} [∀ p, Fintype (κ p)]
  (patch : ∀ p, κ p → Patch (B p))
  (maps : ∀ p, RellichNativeSource.ReceivingMaps (B p) (R1 p) (ΓS p)
    (C p) (g p) (hC p) (hΓ p) (NS p) m (patch p))

abbrev Source (j : ℕ) := PiLp 2 (fun p => completedCore ((NS p).form j))
abbrev Target (j : ℕ) := PiLp 2 (fun p => completedCore ((NT p).form j))

local instance invariantSourceAdd (p : Piece) : AddCommGroup (ΓS p) := Submodule.addCommGroup _
local instance invariantSourceModule (p : Piece) : Module ℝ (ΓS p) := inferInstance
local instance invariantTargetAdd (p : Piece) : AddCommGroup (ΓT p) := Submodule.addCommGroup _
local instance invariantTargetModule (p : Piece) : Module ℝ (ΓT p) := inferInstance

def sourceCoreInsertion (j : ℕ) (a : ∀ p, ΓS p) : Source A V B R1 ΓS C g NS j :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun p => completedCore ((NS p).form j))).symm
    (fun p => coreInsertion ((NS p).form j) (a p))
def targetCoreInsertion (j : ℕ) (a : ∀ p, ΓT p) : Target A V B R0 Ra R2 H ΓT C g NT j :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun p => completedCore ((NT p).form j))).symm
    (fun p => coreInsertion ((NT p).form j) (a p))

/- The N11/I13 output is the actual bounded target projection together
with its dense-core map. Its codomain already imposes the original native
global constraints and self-duality. -/
structure N11TargetProjection where
  same_physical_weight : ∀ p, (NS p).weight = (NT p).weight
  same_physical_partition : ∀ p, (NS p).globalCutoff = (NT p).globalCutoff
  coreMap : ((p : Piece) → ΓS p) →ₗ[ℝ] ((p : Piece) → ΓT p)
  boundedMap : Source A V B R1 ΓS C g NS m →L[ℝ] Target A V B R0 Ra R2 H ΓT C g NT m
  core_readback : ∀ a, boundedMap (sourceCoreInsertion A V B R1 ΓS C g NS m a) =
    targetCoreInsertion A V B R0 Ra R2 H ΓT C g NT m (coreMap a)

def compactBands : Source A V B R1 ΓS C g NS (m+1) →L[ℝ] Source A V B R1 ΓS C g NS m :=
  RellichPhysicalProducts.physicalSum fun p => RellichNativeSource.compactBand
    (B p) (R1 p) (ΓS p) (C p) (g p) (hC p) (hΓ p) (NS p) m (patch p) (maps p)

theorem compactBands_eq_original
    (I : ∀ p, completedCore ((NS p).form (m+1)) →L[ℝ] completedCore ((NS p).form m))
    (hI : ∀ p a, I p (coreInsertion ((NS p).form (m+1)) a) =
      coreInsertion ((NS p).form m) ((maps p).bandCut a)) :
    compactBands A V B R1 ΓS C g hC hΓ NS m patch maps =
      RellichPhysicalProducts.physicalSum I := by
  unfold compactBands
  apply congrArg (fun J => RellichPhysicalProducts.physicalSum J)
  funext p
  exact RellichNativeSource.compactBand_eq_original
    (B p) (R1 p) (ΓS p) (C p) (g p) (hC p) (hΓ p) (NS p) m (patch p) (maps p) (I p) (hI p)

theorem compactBands_compact : IsCompactOperator
    (compactBands A V B R1 ΓS C g hC hΓ NS m patch maps) :=
  RellichPhysicalProducts.physicalSum_compact _ fun p =>
    RellichNativeSource.compactBand_compact
      (B p) (R1 p) (ΓS p) (C p) (g p) (hC p) (hΓ p) (NS p) m (patch p) (maps p)

theorem compactBands_core (a : ∀ p, ΓS p) :
    compactBands A V B R1 ΓS C g hC hΓ NS m patch maps
      (sourceCoreInsertion A V B R1 ΓS C g NS (m+1) a) =
    sourceCoreInsertion A V B R1 ΓS C g NS m (fun p => (maps p).bandCut (a p)) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun p => completedCore ((NS p).form m))).injective
  funext p
  exact RellichNativeSource.compactBand_core
    (B p) (R1 p) (ΓS p) (C p) (g p) (hC p) (hΓ p) (NS p) m (patch p) (maps p) (a p)

variable (N11 : N11TargetProjection A V B R1 R0 Ra R2 H ΓS ΓT C g NS NT m)

def targetCompactBands : Source A V B R1 ΓS C g NS (m+1) →L[ℝ]
    Target A V B R0 Ra R2 H ΓT C g NT m :=
  N11.boundedMap.comp (compactBands A V B R1 ΓS C g hC hΓ NS m patch maps)

theorem targetCompactBands_eq_original
    (I : ∀ p, completedCore ((NS p).form (m+1)) →L[ℝ] completedCore ((NS p).form m))
    (hI : ∀ p a, I p (coreInsertion ((NS p).form (m+1)) a) =
      coreInsertion ((NS p).form m) ((maps p).bandCut a)) :
    targetCompactBands A V B R1 R0 Ra R2 H ΓS ΓT C g hC hΓ NS NT m patch maps N11 =
      N11.boundedMap.comp (RellichPhysicalProducts.physicalSum I) := by
  rw [targetCompactBands,compactBands_eq_original A V B R1 ΓS C g hC hΓ NS m patch maps I hI]

theorem targetCompactBands_core (a : ∀ p, ΓS p) :
    targetCompactBands A V B R1 R0 Ra R2 H ΓS ΓT C g hC hΓ NS NT m patch maps N11
      (sourceCoreInsertion A V B R1 ΓS C g NS (m+1) a) =
    targetCoreInsertion A V B R0 Ra R2 H ΓT C g NT m
      (N11.coreMap (fun p => (maps p).bandCut (a p))) := by
  change N11.boundedMap (compactBands A V B R1 ΓS C g hC hΓ NS m patch maps
    (sourceCoreInsertion A V B R1 ΓS C g NS (m+1) a)) = _
  rw [compactBands_core,N11.core_readback]

/- N11 supplies the bounded projection into the genuine I13/I14 target.
This theorem constructs the compact map and its convergent subsequence in
that actual target, at the requested fixed k=m+1. No whole-cap embedding
or target compactness is assumed. -/
theorem N12_target_compact
    (_same_weights : ∀ p, (NS p).weight = (NT p).weight) :
    IsCompactOperator
      (targetCompactBands A V B R1 R0 Ra R2 H ΓS ΓT C g hC hΓ NS NT m patch maps N11) :=
  (compactBands_compact A V B R1 ΓS C g hC hΓ NS m patch maps).clm_comp N11.boundedMap

theorem N12_target_convergence
    (same_weights : ∀ p, (NS p).weight = (NT p).weight)
    (a : ℕ → Source A V B R1 ΓS C g NS (m+1)) (r : ℝ) (ha : ∀ k, ‖a k‖ ≤ r) :
    ∃ b : Target A V B R0 Ra R2 H ΓT C g NT m, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => targetCompactBands
        A V B R1 R0 Ra R2 H ΓS ΓT C g hC hΓ NS NT m patch maps N11 (a (φ k)))
        atTop (𝓝 b) := by
  have hc := (N12_target_compact A V B R1 R0 Ra R2 H ΓS ΓT C g hC hΓ NS NT m patch maps
    N11 same_weights).isCompact_closure_image_closedBall
      (f := (targetCompactBands A V B R1 R0 Ra R2 H ΓS ΓT C g hC hΓ NS NT m patch maps N11).toLinearMap) r
  have hm (k : ℕ) : targetCompactBands
      A V B R1 R0 Ra R2 H ΓS ΓT C g hC hΓ NS NT m patch maps N11 (a k) ∈
      closure ((targetCompactBands A V B R1 R0 Ra R2 H ΓS ΓT C g hC hΓ NS NT m patch maps N11) ''
        Metric.closedBall 0 r) :=
    subset_closure ⟨a k,by simpa only [Metric.mem_closedBall,dist_zero_right] using ha k,rfl⟩
  obtain ⟨b,_hb,φ,hφ,ht⟩ := hc.isSeqCompact hm
  exact ⟨b,φ,hφ,ht⟩

end P053.RellichSixPieces

#print axioms P053.RellichNativeFinite.assembled_compact
#print axioms P053.RellichNativeSource.D07_actual_inclusion_compact
#print axioms P053.RellichSixPieces.N12_target_compact
#print axioms P053.RellichSixPieces.N12_target_convergence

#print axioms P053.RellichNativeSource.compactBand_eq_original
#print axioms P053.RellichSixPieces.targetCompactBands_eq_original

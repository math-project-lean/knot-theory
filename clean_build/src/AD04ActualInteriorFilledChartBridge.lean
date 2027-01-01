import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualData
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set Function Manifold Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

local notation "L₄" => EuclideanSpace ℝ (Fin 4)
local notation "D₄" => (Fin 3 → ℝ) × ℝ
local notation "ID" => modelWithCornersSelf ℝ D₄
local notation "IF" => modelWithCornersEuclideanHalfSpace 4
local notation "IT" => modelWithCornersSelf ℝ ℝ
local notation "IL" => modelWithCornersSelf ℝ L₄
local notation "ILT" => modelWithCornersSelf ℝ (L₄ × ℝ)

variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ} {hn : 0 < n}

/-- The literal original generator is in the exact GC01 certificate's
atlas, not just an atlas on an abstract copy of the double. -/
theorem gc01Data_actualInteriorChart_mem_atlas (W : GC01Data x d n hn)
    (side : Bool) (p : CapFilledCarrier x d n) :
    actualDoubleInteriorChart x d n hn side p ∈ W.atlas.atlas := by
  have h := W.certificate
  unfold ActualDoubleCertificate at h
  dsimp only at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hAtlas,_,_,_⟩ := h
  rw [hAtlas]
  exact Or.inr ⟨(side,p),rfl⟩

private theorem actualInteriorBridge_isManifold (W : GC01Data x d n hn) :
    letI := W.atlas
    IsManifold ID ∞ (ActualAuxiliaryDouble x d n hn) := by
  have h := W.certificate
  unfold ActualDoubleCertificate at h
  dsimp only at h
  obtain ⟨_,_,_,_,_,_,_,_,_,hm,_,_,_,_⟩ := h
  exact hm

/-- An ambient smooth map on the literal auxiliary double has a genuine
smooth linear-coordinate extension on the retained original interior
chart. Only actual first-copy interior values are read back. -/
theorem actualAD04_interiorFilledChartExtension
    (p₀ p₁ a₀ a₁ : CapFilledCarrier x d n) (t₀ : ℝ)
    (f : ActualAuxiliaryDouble x d n hn × ℝ → ActualAuxiliaryDouble x d n hn) :
    let W := actualGC01Data x d n hn
    letI := W.atlas
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let B := actualBoundary x d n hn
    let E₀ := extChartAt IF p₀
    let E₁ := extChartAt IF p₁
    a₀ ∈ (chartAt (EuclideanHalfSpace 4) p₀).source ∩ Bᶜ →
    a₁ ∈ (chartAt (EuclideanHalfSpace 4) p₁).source ∩ Bᶜ →
    f (inclusion B true a₀,t₀) = inclusion B true a₁ →
    ContMDiffAt ((ID).prod IT) ID ∞ f (inclusion B true a₀,t₀) →
    ∃ F : L₄ × ℝ → L₄,
      ContDiffAt ℝ ∞ F (E₀ a₀,t₀) ∧
      ∀ (u v : CapFilledCarrier x d n) (t : ℝ),
        u ∈ (chartAt (EuclideanHalfSpace 4) p₀).source ∩ Bᶜ →
        v ∈ (chartAt (EuclideanHalfSpace 4) p₁).source ∩ Bᶜ →
        f (inclusion B true u,t) = inclusion B true v →
        F (E₀ u,t) = E₁ v := by
  dsimp only
  let W := actualGC01Data x d n hn
  let := W.atlas
  let := actualInteriorBridge_isManifold W
  let := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let M := ActualAuxiliaryDouble x d n hn
  let B := actualBoundary x d n hn
  let E₀ := extChartAt IF p₀
  let E₁ := extChartAt IF p₁
  let C₀ := actualDoubleInteriorChart x d n hn true p₀
  let C₁ := actualDoubleInteriorChart x d n hn true p₁
  intro ha₀ ha₁ hmap hf
  have hmax₀ : C₀ ∈ IsManifold.maximalAtlas ID ∞ M :=
    IsManifold.subset_maximalAtlas (gc01Data_actualInteriorChart_mem_atlas W true p₀)
  have hmax₁ : C₁ ∈ IsManifold.maximalAtlas ID ∞ M :=
    IsManifold.subset_maximalAtlas (gc01Data_actualInteriorChart_mem_atlas W true p₁)
  have hsrc₀ (u : CapFilledCarrier x d n)
      (hu : u ∈ (chartAt (EuclideanHalfSpace 4) p₀).source ∩ Bᶜ) :
      inclusion B true u ∈ C₀.source := by
    change inclusion B true u ∈ (actualDoubleInteriorChart x d n hn true p₀).source
    rw [actualDoubleInteriorChart_source]
    exact ⟨u,hu,rfl⟩
  have hsrc₁ : inclusion B true a₁ ∈ C₁.source := by
    change inclusion B true a₁ ∈ (actualDoubleInteriorChart x d n hn true p₁).source
    rw [actualDoubleInteriorChart_source]
    exact ⟨a₁,ha₁,rfl⟩
  have hr₀ (u : CapFilledCarrier x d n)
      (hu : u ∈ (chartAt (EuclideanHalfSpace 4) p₀).source ∩ Bᶜ) :
      C₀ (inclusion B true u) = tangentNormalSplit4 (E₀ u) :=
    actualDoubleInteriorChart_forward x d n hn true p₀ u hu
  have hCv : tangentNormalSplit4 (E₀ a₀) ∈ C₀.target := by
    rw [← hr₀ a₀ ha₀]
    exact C₀.map_source (hsrc₀ a₀ ha₀)
  let z₀ : L₄ × ℝ := (E₀ a₀,t₀)
  let Z : L₄ × ℝ → M × ℝ := fun z => (C₀.symm (tangentNormalSplit4 z.1),z.2)
  let F : L₄ × ℝ → L₄ := fun z => tangentNormalSplit4.symm (C₁ (f (Z z)))
  have hZread (u : CapFilledCarrier x d n)
      (hu : u ∈ (chartAt (EuclideanHalfSpace 4) p₀).source ∩ Bᶜ) (t : ℝ) :
      Z (E₀ u,t) = (inclusion B true u,t) := by
    change (C₀.symm (tangentNormalSplit4 (E₀ u)),t) = (inclusion B true u,t)
    rw [← hr₀ u hu, C₀.left_inv (hsrc₀ u hu)]
  have hlin : ContMDiffAt ILT ID ∞ (fun z : L₄ × ℝ => tangentNormalSplit4 z.1) z₀ :=
    (tangentNormalSplit4.toContinuousLinearMap.contDiff.comp contDiff_fst).contDiffAt.contMDiffAt
  have htime : ContMDiffAt ILT IT ∞ (Prod.snd : L₄ × ℝ → ℝ) z₀ :=
    (contDiff_snd.contDiffAt : ContDiffAt ℝ ∞ (Prod.snd : L₄ × ℝ → ℝ) z₀).contMDiffAt
  have hcinv : ContMDiffAt ID ID ∞ (C₀.symm : D₄ → M) (tangentNormalSplit4 (E₀ a₀)) :=
    contMDiffAt_symm_of_mem_maximalAtlas hmax₀ hCv
  have hZ : ContMDiffAt ILT ((ID).prod IT) ∞ Z z₀ :=
    (hcinv.comp z₀ hlin).prodMk htime
  have hF₀ : ContMDiffAt ((ID).prod IT) ID ∞ f (Z z₀) := by
    rw [show Z z₀ = (inclusion B true a₀,t₀) from hZread a₀ ha₀ t₀]
    exact hf
  have htarget : f (Z z₀) ∈ C₁.source := by
    rw [show Z z₀ = (inclusion B true a₀,t₀) from hZread a₀ ha₀ t₀, hmap]
    exact hsrc₁
  have hcin : ContMDiffAt ID ID ∞ (C₁ : M → D₄) (f (Z z₀)) :=
    contMDiffAt_of_mem_maximalAtlas hmax₁ htarget
  have hback : ContMDiffAt ID IL ∞ (tangentNormalSplit4.symm : D₄ → L₄) (C₁ (f (Z z₀))) :=
    tangentNormalSplit4.symm.toContinuousLinearMap.contDiff.contDiffAt.contMDiffAt
  have hF : ContMDiffAt ILT IL ∞ F z₀ :=
    hback.comp z₀ (hcin.comp z₀ (hF₀.comp z₀ hZ))
  refine ⟨F,contMDiffAt_iff_contDiffAt.mp hF,?_⟩
  intro u v t hu hv hvalue
  have hr₁ : C₁ (inclusion B true v) = tangentNormalSplit4 (E₁ v) :=
    actualDoubleInteriorChart_forward x d n hn true p₁ v hv
  change tangentNormalSplit4.symm (C₁ (f (Z (E₀ u,t)))) = E₁ v
  rw [hZread u hu t, hvalue, hr₁, ContinuousLinearEquiv.symm_apply_apply]

#print axioms gc01Data_actualInteriorChart_mem_atlas
#print axioms actualAD04_interiorFilledChartExtension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

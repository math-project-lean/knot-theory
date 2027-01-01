import P013AmbientArcFilled
import P013SmoothPrism

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Manifold Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

local notation "D₄" => (Fin 3 → ℝ) × ℝ
local notation "ID" => modelWithCornersSelf ℝ D₄
local notation "IF" => modelWithCornersEuclideanHalfSpace 4
local notation "IT" => modelWithCornersSelf ℝ ℝ

variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ} {hn : 0 < n}

/-- Converts the genuine open ambient prism of the same homotopy to the
original filled smooth-simplex interface, for every valid source chart center. -/
theorem actualAD04_interiorChartPrismExtension
    {X : Type} [TopologicalSpace X]
    (j : C(X,ActualAuxiliaryDouble x d n hn)) (ι : C(X,CapFilledCarrier x d n))
    (h : C(unitInterval × X,X))
    (A : ActualAuxiliaryDouble x d n hn × ℝ → ActualAuxiliaryDouble x d n hn)
    (U : Set (ActualAuxiliaryDouble x d n hn × ℝ)) :
    let W := actualGC01Data x d n hn
    letI := W.atlas
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let B := actualBoundary x d n hn
    (∀ y, ι y ∈ Bᶜ) →
    (∀ y, inclusion B true (ι y) = j y) →
    (∀ q : unitInterval × X, A (j q.2,q.1.val) = j (h q)) →
    IsOpen U → (∀ q : unitInterval × X, (j q.2,q.1.val) ∈ U) →
    ContMDiffOn ((ID).prod IT) ID ∞ A U →
    P013SmoothPrism.ChartPrismExtension IF ι h := by
  dsimp only
  let W := actualGC01Data x d n hn
  let := W.atlas
  let := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let B := actualBoundary x d n hn
  intro hInterior hFirst hArc hU hUpt hSmooth
  intro y t p hp
  let p' := ι (h (t,y))
  have hy : ι y ∈ (chartAt (EuclideanHalfSpace 4) p).source ∩ Bᶜ :=
    ⟨by simpa only [extChartAt_source] using hp,hInterior y⟩
  have hy' : p' ∈ (chartAt (EuclideanHalfSpace 4) p').source ∩ Bᶜ :=
    ⟨mem_chart_source (EuclideanHalfSpace 4) p',hInterior (h (t,y))⟩
  have hmap : A (inclusion B true (ι y),t.val) = inclusion B true p' := by
    rw [hFirst y,hFirst (h (t,y))]
    exact hArc (t,y)
  have hcenter : (inclusion B true (ι y),t.val) ∈ U := by
    rw [hFirst y]
    exact hUpt (t,y)
  obtain ⟨F,V,hV,hv,hF,hread⟩ :=
    actualAD04_interiorFilledChartOpenExtension p p' (ι y) p' t.val A U
      hy hy' hmap hU hcenter hSmooth
  refine ⟨p',V,F,hV,hv,?_,?_⟩
  · intro z hz
    exact ((hF z hz).contDiffAt (hV.mem_nhds hz)).contMDiffAt
  · intro q hq hqV
    have hq' : ι q.2 ∈ (chartAt (EuclideanHalfSpace 4) p).source ∩ Bᶜ :=
      ⟨by simpa only [extChartAt_source] using hq,hInterior q.2⟩
    have hmap' : A (inclusion B true (ι q.2),q.1.val) = inclusion B true (ι (h q)) := by
      rw [hFirst q.2,hFirst (h q)]
      exact hArc q
    have result := hread (ι q.2) (ι (h q)) q.1.val hq' hqV hmap'
    exact ⟨by simpa only [extChartAt_source] using result.1.1,result.2⟩

#print axioms actualAD04_interiorChartPrismExtension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

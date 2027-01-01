import DR01ActualFilledHomotopy
import DR01ActualLocalGeometry
import DR01OpenLiftSmooth

noncomputable section
set_option autoImplicit false

open Set Function Filter Manifold Topology
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local notation "F" => CapFilledCarrier x d n
local notation "B" => actualBoundary x d n hn
local notation "DM" => ActualAuxiliaryDouble x d n hn
local notation "IF" => modelWithCornersEuclideanHalfSpace 4
local notation "IB" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "Face" => range (inclusion B true) \ range (actualInteriorInclusion x d n hn)

theorem copyConjugateHomotopy_base_boundary
    (V : TopologicalSpace.Opens F) (S : Set DM) (E : V ≃ₜ ↥S)
    (hE : ∀ y : V, (E y).val = inclusion B true y.val)
    (b : ↥S) (hb : b.val ∈ Face) : (E.symm b).val ∈ B := by
  apply (actual_trueCopy_boundary_iff x d n hn (E.symm b).val).mp
  have he := hE (E.symm b)
  rw [E.apply_symm_apply] at he
  rwa [← he]

/-- Face preservation for the original GC12 homotopy becomes preservation
of exactly the original SC01 boundary after the literal copy transport. -/
theorem copyConjugateHomotopy_preserves_actual_boundary
    (V : TopologicalSpace.Opens F) (S : Set DM) (E : V ≃ₜ ↥S)
    (hE : ∀ y : V, (E y).val = inclusion B true y.val) (b : ↥S)
    (H : (ContinuousMap.id ↥S).Homotopy (ContinuousMap.const ↥S b))
    (hface : ∀ q : unitInterval × ↥S, q.2.val ∈ Face → (H q).val ∈ Face)
    (q : unitInterval × V) (hq : q.2.val ∈ B) :
    (copyConjugateHomotopy E b H q).val ∈ B := by
  have hin : (E q.2).val ∈ Face := by
    rw [hE q.2]
    exact (actual_trueCopy_boundary_iff x d n hn q.2.val).mpr hq
  have hout := hface (q.1, E q.2) hin
  have he := hE (E.symm (H (q.1, E q.2)))
  rw [E.apply_symm_apply] at he
  apply (actual_trueCopy_boundary_iff x d n hn
    (copyConjugateHomotopy E b H q).val).mp
  change inclusion B true (E.symm (H (q.1, E q.2))).val ∈ Face
  rwa [← he]

/-- The boundary homotopy has the same literal underlying values, expressed
in the actual open boundary manifold. Its off-cylinder values only totalize
the map and are never part of the homotopy. -/
def actualLocalBoundaryHomotopy
    (V : TopologicalSpace.Opens F) (f : ℝ × V → F) (b : V) (hb : b.val ∈ B) :
    ℝ × actualOpenBoundary x d n hn V → actualOpenBoundary x d n hn V :=
  openLift (actualOpenBoundary x d n hn V)
    (actualBoundaryLift x d n hn
      (fun q : ℝ × actualOpenBoundary x d n hn V =>
        f (q.1, localBoundaryInclusion x d n hn V q.2)) ⟨b.val, hb⟩)
    ⟨⟨b.val, hb⟩, b.property⟩

theorem actualLocalBoundaryHomotopy_val
    (V : TopologicalSpace.Opens F) (f : ℝ × V → F) (b : V) (hb : b.val ∈ B)
    (hm : MapsTo f (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) V)
    (hface : MapsTo (fun q : ℝ × actualOpenBoundary x d n hn V =>
        f (q.1, localBoundaryInclusion x d n hn V q.2))
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set (actualOpenBoundary x d n hn V))) B)
    (q : ℝ × actualOpenBoundary x d n hn V) (hq : q.1 ∈ Icc (0 : ℝ) 1) :
    (actualLocalBoundaryHomotopy x d n hn V f b hb q).val.val =
      f (q.1, localBoundaryInclusion x d n hn V q.2) := by
  let g := fun z : ℝ × actualOpenBoundary x d n hn V =>
    f (z.1, localBoundaryInclusion x d n hn V z.2)
  let L := actualBoundaryLift x d n hn g ⟨b.val, hb⟩
  have hL : (L q).val = g q := actualBoundaryLift_val x d n hn g ⟨b.val, hb⟩ q (hface ⟨hq, mem_univ _⟩)
  have hV : L q ∈ actualOpenBoundary x d n hn V := by
    change (L q).val ∈ V
    rw [hL]
    exact hm ⟨hq, mem_univ _⟩
  change (openLift (actualOpenBoundary x d n hn V) L ⟨⟨b.val, hb⟩, b.property⟩ q).val.val = g q
  rw [openLift_val _ _ _ _ hV, hL]

theorem actualLocalBoundaryHomotopy_square
    (V : TopologicalSpace.Opens F) (f : ℝ × V → F) (b : V) (hb : b.val ∈ B)
    (hm : MapsTo f (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) V)
    (hface : MapsTo (fun q : ℝ × actualOpenBoundary x d n hn V =>
        f (q.1, localBoundaryInclusion x d n hn V q.2))
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set (actualOpenBoundary x d n hn V))) B)
    (q : ℝ × actualOpenBoundary x d n hn V) (hq : q.1 ∈ Icc (0 : ℝ) 1) :
    localBoundaryInclusion x d n hn V (actualLocalBoundaryHomotopy x d n hn V f b hb q) =
      openLift V f b (q.1, localBoundaryInclusion x d n hn V q.2) := by
  apply Subtype.ext
  change (actualLocalBoundaryHomotopy x d n hn V f b hb q).val.val = _
  rw [actualLocalBoundaryHomotopy_val x d n hn V f b hb hm hface q hq,
    openLift_val V f b _ (hm ⟨hq, mem_univ _⟩)]

/-- The actual local boundary lift is jointly smooth within the closed
time interval. The original boundary inclusion and the original boundary
charts determine this proof. -/
theorem actualLocalBoundaryHomotopy_contMDiffOn
    (V : TopologicalSpace.Opens F) (f : ℝ × V → F) (b : V) (hb : b.val ∈ B)
    (hm : MapsTo f (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) V)
    (hface : MapsTo (fun q : ℝ × actualOpenBoundary x d n hn V =>
        f (q.1, localBoundaryInclusion x d n hn V q.2))
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set (actualOpenBoundary x d n hn V))) B) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    ContMDiffOn (𝓘(ℝ, ℝ).prod IF) IF ∞ f (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod IB) IB ∞ (actualLocalBoundaryHomotopy x d n hn V f b hb)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set (actualOpenBoundary x d n hn V))) := by
  let := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let := actualBoundaryChartedSpace x d n hn
  let BV := actualOpenBoundary x d n hn V
  let pre := fun q : ℝ × BV => (q.1, localBoundaryInclusion x d n hn V q.2)
  let g := fun q : ℝ × BV => f (pre q)
  let L := actualBoundaryLift x d n hn g ⟨b.val, hb⟩
  let domain := Icc (0 : ℝ) 1 ×ˢ (univ : Set BV)
  intro hf
  have hp : ContMDiff (𝓘(ℝ, ℝ).prod IB) (𝓘(ℝ, ℝ).prod IF) ∞ pre :=
    contMDiff_id.prodMap (localBoundaryInclusion_smooth x d n hn V)
  have hpre : MapsTo pre domain (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) :=
    fun _ hq => ⟨hq.1, mem_univ _⟩
  have hg : ContMDiffOn (𝓘(ℝ, ℝ).prod IB) IF ∞ g domain :=
    hf.comp hp.contMDiffOn hpre
  have hL : ContMDiffOn (𝓘(ℝ, ℝ).prod IB) IB ∞ L domain :=
    actualBoundaryLift_contMDiffOn x d n hn (𝓘(ℝ, ℝ).prod IB) g ⟨b.val, hb⟩ domain hface hg
  have hmap : MapsTo L domain BV := by
    intro q hq
    change (L q).val ∈ V
    rw [actualBoundaryLift_val x d n hn g ⟨b.val, hb⟩ q (hface hq)]
    exact hm (hpre hq)
  exact openLift_contMDiffOn IB (𝓘(ℝ, ℝ).prod IB) BV L
    ⟨⟨b.val, hb⟩, b.property⟩ domain hmap hL

#print axioms copyConjugateHomotopy_preserves_actual_boundary
#print axioms actualLocalBoundaryHomotopy_square
#print axioms actualLocalBoundaryHomotopy_contMDiffOn

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

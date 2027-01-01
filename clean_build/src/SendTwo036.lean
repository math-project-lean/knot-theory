import EmbedTwo036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set
open Filter
open Function
open MeasureTheory
open Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart
open Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets
open NativeInvariantSmoothing
open P038Geometry


open SC01
open Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PS" => (Plane × ℝ)
local notation "euS" => 𝓘(ℝ,Plane × ℝ)
local notation "piH" => (eu).prod 𝓘(ℝ,ℝ)
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

open P043LocalQuotientAtlas
open P037OriginalFlat
variable [T2Space M] {n : ℕ} {ι : Type u} {X : Type u} [TopologicalSpace X]
  (C : ι → Patch M) (base : ZMod n → Diffeomorph (eu) (eu) M M ∞)
  (D : CoverData (eu) C base X)
local notation "A" => P043LocalQuotientAtlas.atlas (eu) C base D
local notation "J" => P043LocalQuotientAtlas.Arrow (ι:=ι) (n:=n)
local notation "ds" => changeMap (eu) C base
local notation "dl" => changeDerivative (eu) C base

open NativeCompactCore
variable {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {B' : NativeAdjointData (P043LocalQuotientAtlas.atlas (eu) C base D) (fun _ => W)}
  (R : NativeAlternatingTensorData (P043LocalQuotientAtlas.atlas (eu) C base D) (fun _ => W) B' 2)
  (T : ℂ →L[ℝ] W)
  (χ : ZMod n → ℂ)
local notation "Alt" => fun _ : ι => NativeAlternating 4 2 W
local notation "KT" => Core (A) (Alt) R.toNativeLinearTransport


theorem embed2_core (a : NForm M 2) (h : ∀ l, pb (base l).contMDiff 2 a = χ l • a)
    (hc : IsCompact (supportF a))
    (hd : ∀ i k w, B'.deck i k (T w) = T (χ (D.localIndex i k) * w))
    (ha : ∀ (l : J) z w, B'.transition l z (T w) = T (χ l.shift * w)) :
    embed2 C T a ∈ (KT) := by
  refine ⟨embed2_smooth C T a,⟨?_,?_⟩,⟨D.projection '' supportF a,hc.image D.projection_continuous,?_⟩,?_⟩
  · intro i k z hz
    have ht : z ∈ ((ds) (D.localIndex i k) i i).source := by
      rw [local_source (eu) C base D i k]; exact hz
    apply ContinuousAlternatingMap.ext
    intro v
    exact (embed2_transform C base T χ a h (D.localIndex i k) i i z ht
      (B'.deck i k) (hd i k) v).trans (R.deck_apply i k z hz (embed2 C T a i z) v).symm
  · intro l z hz
    apply ContinuousAlternatingMap.ext
    intro v
    exact (embed2_transform C base T χ a h l.shift l.source l.target z hz
      (B'.transition l z) (ha l z) v).trans (R.overlap_apply l z hz (embed2 C T a l.source z) v).symm
  · intro i z hz hs
    have hz0 : (C i).symm z ∉ supportF a := fun ht => hs (mem_image_of_mem _ ht)
    rw [embed2_at C T a i z hz]
    apply ContinuousAlternatingMap.ext
    intro v
    change T (face (C i).symm a.val z v) = 0
    rw [face_at,zero_outside a hz0]
    exact map_zero T
  intro i z hz
  exact indicator_of_notMem hz _

def send2 {F : Type w} [AddCommGroup F] [Module ℝ F] (g : F →ₗ[ℝ] NForm M 2)
    (h : ∀ u l, pb (base l).contMDiff 2 (g u) = χ l • g u)
    (hc : ∀ u, IsCompact (supportF (g u)))
    (hd : ∀ i k w, B'.deck i k (T w) = T (χ (D.localIndex i k) * w))
    (ha : ∀ (l : J) z w, B'.transition l z (T w) = T (χ l.shift * w)) :
    F →ₗ[ℝ] ↥(KT) where
  toFun u := ⟨_,embed2_core C base D R T χ (g u) (h u) (hc u) hd ha⟩
  map_add' u v := by
    apply Subtype.ext
    funext i z
    change embed2 C T (g (u+v)) i z = embed2 C T (g u) i z + embed2 C T (g v) i z
    by_cases hz : z ∈ (C i).target
    · rw [embed2_at _ _ _ _ _ hz,embed2_at _ _ _ _ _ hz,embed2_at _ _ _ _ _ hz,map_add]
      apply ContinuousAlternatingMap.ext
      intro r
      exact T.map_add (coord (C i) (g u).val z r) (coord (C i) (g v).val z r)
    simp [embed2,hz]
  map_smul' t u := by
    apply Subtype.ext
    funext i z
    change embed2 C T (g (t • u)) i z = t • embed2 C T (g u) i z
    by_cases hz : z ∈ (C i).target
    · rw [embed2_at _ _ _ _ _ hz,embed2_at _ _ _ _ _ hz,map_smul]
      apply ContinuousAlternatingMap.ext
      intro r
      exact T.map_smul t (coord (C i) (g u).val z r)
    simp [embed2,hz]

#print axioms embed2_core
#print axioms send2
end Knot036.Tail
end

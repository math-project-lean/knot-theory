import TransferColour036
import ColourJet036
import ColourSD036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 11900
set_option linter.unusedSectionVars false
open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Knot036.Recolour
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Knot036.NativeGraph Knot036.Cutoff
open P036OriginalTargetDensity P043NativeChannelCores P039OriginalChannelDensity
open NativePositiveWeights NativeFiniteJets NativeCompactCore
open P053N12OriginalChannelDifferential I13OriginalNormalizedConjugation
open P043ChannelMeasureTransport

universe u v
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
  {V W : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, NormedAddCommGroup (W i)] [∀ i, InnerProductSpace ℝ (W i)]
  {g : NativeMetricData A} {L : NativeAtlasLaws A}

variable (P : Paint g L V) (Q : Paint g L W)
  (e : ∀ i, V i ≃ₗᵢ[ℝ] W i)
  (hd : ∀ i k v, e i (P.B.deck i k v) = Q.B.deck i k (e i v))
  (ha : ∀ a z v, e (A.targetChart a) (P.B.transition a z v) =
    Q.B.transition a z (e (A.sourceChart a) v))
  (hs : ∀ i z, z ∈ A.domain i → StarCopy Q.H i z P.H i z
    (ContinuousLinearEquiv.refl ℝ A.Model) (e i))
local notation "ord" => orderedEquiv (B := P.B) (B' := Q.B) e hd ha

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]
  (h4 : A.dimension = 4) (μ : Measure M) [IsFiniteMeasureOnCompacts μ] (w : BaseWeight A)
local notation "D" => channel P h4 μ w
local notation "E" => channel Q h4 μ w
local notation "U₁" => ord (P.T 1) (Q.T 1)
local notation "U₂" => pairMap P Q e hd ha hs
local notation "sw" => NativePositiveWeights.coreEquiv (P.T 1).toNativeLinearTransport w
local notation "tw" => NativePositiveWeights.coreEquiv (Q.T 1).toNativeLinearTransport w
local notation "sv" => targetEquiv (P.T 0) P.R P.H w
local notation "tv" => targetEquiv (Q.T 0) Q.R Q.H w

theorem commute_plain (s : (D).SourceCore) :
    plain E Q.laws (U₁ s) = U₂ (plain D P.laws s) := by
  let t := U₁ s
  have he (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
      (plain E Q.laws t).1.val i z Fin.elim0 = e i ((plain D P.laws s).1.val i z Fin.elim0) ∧
      ∀ a, (plain E Q.laws t).2.val.val i z a = e i ((plain D P.laws s).2.val.val i z a) := by
    have he0 := project_colour e P.C Q.C g P.H Q.H i z hz (s.val i) (t.val i)
      (((NativeCompactCore.core_smooth s i).contDiffAt ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp))
      (((NativeCompactCore.core_smooth t i).contDiffAt ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp))
      (Filter.Eventually.of_forall fun _ _ => rfl)
      (fun v u => (Q.connection i z v u).trans (P.connection i z v u).symm)
      (P.colour_zero i z) (Q.colour_zero i z) (hs i z hz)
    have h1 := plain_read D P.laws s i z hz
    have h2 := plain_read E Q.laws t i z hz
    constructor
    · exact (congrArg Prod.fst h2).trans (he0.1.trans
        (congrArg (e i) (congrArg Prod.fst h1).symm))
    · intro a
      exact (congrArg (fun t => t.2 a) h2).trans ((he0.2 a).trans
        (congrArg (e i) (congrArg (fun t => t.2 a) h1).symm))
  apply Prod.ext
  · apply NativeCompactCore.ext_on
    intro i z hz
    apply ContinuousMultilinearMap.ext
    intro a
    have ha0 : a = Fin.elim0 := Subsingleton.elim _ _
    subst a
    exact (he i z hz).1
  · apply Subtype.ext
    apply NativeCompactCore.ext_on
    intro i z hz
    apply ContinuousAlternatingMap.ext
    exact (he i z hz).2

theorem commute_core (s : (D).SourceCore) :
    nativeCore E Q.laws (U₁ s) = U₂ (nativeCore D P.laws s) := by
  have h1 : tw (U₁ s) = U₁ (sw s) := by
    apply NativeCompactCore.ext
    intro i z
    apply ContinuousMultilinearMap.ext
    intro a
    exact (map_smul (e i) (w.val (A.projection i z)) (s.val i z a)).symm
  have h2 (t : (D).TargetCore) : tv (U₂ t) = U₂ (sv t) := by
    apply Prod.ext
    · apply NativeCompactCore.ext
      intro i z
      apply ContinuousMultilinearMap.ext
      intro a
      exact (map_smul (e i) (w.val (A.projection i z)) (t.1.val i z a)).symm
    · apply Subtype.ext
      apply NativeCompactCore.ext
      intro i z
      apply ContinuousAlternatingMap.ext
      intro a
      exact (map_smul (e i) (w.val (A.projection i z)) (t.2.val.val i z a)).symm
  apply (tv).injective
  refine (weight_read E Q.laws (U₁ s)).symm.trans ?_
  exact (congrArg (plain E Q.laws) h1).trans
    ((commute_plain P Q e hd ha hs h4 μ w (sw s)).trans
      ((congrArg (U₂) (weight_read D P.laws s)).trans (h2 _).symm))

include e hd ha hs in
theorem compare (hf : (piece D P.laws).D.IsFredholm) :
    (piece E Q.laws).D.IsFredholm ∧
      (piece E Q.laws).D.index = (piece D P.laws).D.index := by
  refine Excision.Colour.equal_index (piece D P.laws) (piece E Q.laws) (U₁) (U₂) ?_ ?_ ?_ hf
  · intro s
    exact source_norm P Q h4 μ w e s (U₁ s) (fun _ _ _ _ => rfl)
  · intro t
    exact target_norm P Q h4 μ w e t (U₂ t) (fun i z _ => pair_read P Q e hd ha hs t i z)
  · exact commute_core P Q e hd ha hs h4 μ w

#print axioms commute_plain
#print axioms commute_core
#print axioms compare
end Knot036.Recolour
end

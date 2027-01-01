import ColourCore036
import ColourData036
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
local notation "AltMap" => alternatingEquiv (B := P.B) (B' := Q.B) e hd ha P.R Q.R
local notation "SP" => ActualNativeCores.SelfDual A V P.B P.R P.H
local notation "SQ" => ActualNativeCores.SelfDual A W Q.B Q.R Q.H
local notation "ord" => orderedEquiv (B := P.B) (B' := Q.B) e hd ha

include hs in
theorem sd_iff (a : ActualNativeCores.TwoForm A V P.B P.R) :
    AltMap a ∈ SQ ↔ a ∈ SP := by
  have eq (i : A.Chart) (z : A.Model) :
      ((AltMap) a).val i z =
        P030GG42Retained.alternatingPullbackEquiv 2 (ContinuousLinearEquiv.refl ℝ A.Model) (e i)
          (a.val i z) := by
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  constructor
  · intro h i z hz
    have h0 : Q.H.star i z (((AltMap) a).val i z) = ((AltMap) a).val i z := h i z hz
    rw [eq,hs i z hz] at h0
    exact (P030GG42Retained.alternatingPullbackEquiv 2
      (ContinuousLinearEquiv.refl ℝ A.Model) (e i)).injective h0
  · intro h i z hz
    change Q.H.star i z (((AltMap) a).val i z) = ((AltMap) a).val i z
    rw [eq,hs i z hz,h i z hz]

def dualMap : SP ≃ₗ[ℝ] SQ :=
  (AltMap).ofSubmodules (SP) (SQ) (by
    ext a
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact (sd_iff P Q e hd ha hs b).mpr hb
    · intro h
      exact ⟨(AltMap).symm a,(sd_iff P Q e hd ha hs _).mp
        (by rw [LinearEquiv.apply_symm_apply]; exact h), (AltMap).apply_symm_apply a⟩)

def pairMap : ActualNativeCores.Target A V P.B P.R P.H (P.T 0) ≃ₗ[ℝ]
    ActualNativeCores.Target A W Q.B Q.R Q.H (Q.T 0) :=
  (ord (P.T 0) (Q.T 0)).prodCongr (dualMap P Q e hd ha hs)

theorem pair_read (a : ActualNativeCores.Target A V P.B P.R P.H (P.T 0)) (i : A.Chart)
    (z : A.Model) :
    (pairMap P Q e hd ha hs a).1.val i z Fin.elim0 = e i (a.1.val i z Fin.elim0) ∧
    ∀ v, (pairMap P Q e hd ha hs a).2.val.val i z v = e i (a.2.val.val i z v) :=
  ⟨rfl,fun _ => rfl⟩

#print axioms sd_iff
#print axioms dualMap
#print axioms pairMap
#print axioms pair_read
end Knot036.Recolour
end

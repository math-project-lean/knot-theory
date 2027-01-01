import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08SmallInwardSmooth
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06UniformPositiveWindow
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 410000
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceActualCapInteriorModel SourceCapFilledSmoothManifold
open SC01 SC06 SC07 GC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Bc" => actualBoundary x d n hn
local notation "Oc" => capInteriorOpen x d n hn
local notation "IF" => 𝓡∂ 4
local notation "IR" => 𝓘(ℝ,ℝ)

theorem supportAvoidingPush {A : Set Fc} (hA : IsCompact A) (hAO : A ⊆ (Oc : Set Fc)) :
    ∃ (G : ActualPushGeometryV2 x d n hn) (S : Set Fc),
      IsClosed S ∧ Bc ⊆ S ∧ Disjoint A S ∧
      (∀ p ∉ S, G.push (1,p) = p) ∧
      MapsTo (fun p => G.push (1,p)) S Aᶜ := by
  letI := capFilledChartedSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  letI : CompactSpace Bc := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
  obtain ⟨ε,hε,γ,H,hH,hU,hf,hi,hz,_,_⟩ := actualBoundary_bismooth_collar x d n hn
  have hzero (b : Bc) : (H ⟨(b.val,0),b.property,le_rfl,hε⟩).val = b.val :=
    (hH _).trans (hz b.val b.property)
  let j : Bc × ↥(Ico 0 ε) → CollarDomain Bc ε :=
    fun z => ⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩
  have hj : Continuous j := (continuous_subtype_val.comp continuous_fst |>.prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  let g : C(Bc × ↥(Ico 0 ε), Fc) := ⟨fun z => (H (j z)).val,
    continuous_subtype_val.comp (H.continuous.comp hj)⟩
  obtain ⟨r,hr,hrε,hwindow⟩ := uniform_collar_window hε g Aᶜ hA.isClosed.isOpen_compl
    (fun b => by
      change (H ⟨(b.val,0),b.property,le_rfl,hε⟩).val ∉ A
      rw [hzero b]
      exact fun ha => b.property (hAO ha))
  have hγ (b : Fc) (hb : b ∈ Bc) (t : ℝ) (ht : t ∈ Ico 0 r) : γ (b,t) ∉ A := by
    let bt : ↥(Ico 0 ε) := ⟨t,ht.1,ht.2.trans hrε⟩
    have h := hwindow ⟨b,hb⟩ bt ht.2
    change (H (j (⟨b,hb⟩,bt))).val ∉ A at h
    rwa [hH] at h
  let f : ℝ × Fc → Fc := fun z => smallPush Bc ε r hr hrε.le H z.1 z.2
  have hsm : nativePushSmoothV2 x d n hn f :=
    smallPush_smoothV2 Bc ε γ r hr hrε.le H hH IF hU hf hi (actualBoundary_compact x d n hn)
  have hnormal : nativePushNormalV2 x d n hn f := by
    refine ⟨r,hr,γ,hz,?_⟩
    intro b hb t ht
    let z : CollarDomain Bc ε := ⟨(b,t),hb,ht.1,ht.2.trans_lt (by linarith)⟩
    have he : γ (b,t) = (H z).val := (hH z).symm
    change smallPush Bc ε r hr hrε.le H 1 (γ (b,t)) = _
    rw [he,smallPush_read,hH]
    change γ (b,normalHomotopy r (1,t)) = _
    rw [normalHomotopy_time_stop le_rfl,endpointNormal_constant hr ht.2]
  have hinside (p : Fc) : p ∉ Bc ↔ p ∈ Oc := by simp [actualBoundary]
  let G : ActualPushGeometryV2 x d n hn := ⟨f,hsm,
    fun p _ hs => smallPush_start Bc ε r hr hrε.le H hs p,
    fun p _ hs => smallPush_stop Bc ε r hr hrε.le H hs p,
    fun p hp s => (hinside _).mp (smallPush_preserves_interior Bc ε r hr hrε.le H hε hzero s ((hinside _).mpr hp)),
    fun p => (hinside _).mp (smallPush_end_interior Bc ε r hr hrε.le H hε hzero p),
    hnormal⟩
  let S := smallClosedCollarSlab Bc γ r
  have hSc : IsClosed S := ((actualBoundary_compact x d n hn).prod isCompact_Icc
    |>.image_of_continuousOn (hf.continuousOn.mono
      (fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.trans_lt (by linarith)⟩))).isClosed
  refine ⟨G,S,hSc,?_,?_,?_,?_⟩
  · intro p hp
    exact ⟨(p,0),⟨hp,le_rfl,by linarith⟩,hz p hp⟩
  · apply Set.disjoint_left.mpr
    rintro _ hp ⟨⟨b,t⟩,⟨hb,ht⟩,rfl⟩
    exact hγ b hb t ⟨ht.1,ht.2.trans_lt (by linarith)⟩ hp
  · intro p hp
    exact smallPush_fixed_off_slabV2 Bc ε γ r hr hrε.le H hH 1 hp
  · rintro _ ⟨⟨b,t⟩,⟨hb,ht⟩,rfl⟩
    let z : CollarDomain Bc ε := ⟨(b,t),hb,ht.1,ht.2.trans_lt (by linarith)⟩
    have he : γ (b,t) = (H z).val := (hH z).symm
    change smallPush Bc ε r hr hrε.le H 1 (γ (b,t)) ∉ A
    rw [he,smallPush_read,hH]
    exact hγ b hb _ (smallNormal_inner_slab hr ht)

#print axioms supportAvoidingPush
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08

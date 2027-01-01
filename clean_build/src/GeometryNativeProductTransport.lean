import NativePacketStage
import Mathlib.Analysis.Normed.Operator.Prod
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 350000
open Set Function
open scoped Topology ContDiff BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace P038.NativeProductTransport
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (AL : NativeAtlasLaws A)
  (F G : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
  (R : NativeLinearTransport A F) (S : NativeLinearTransport A G)

def transport : NativeLinearTransport A (fun i => F i × G i) where
  deck i k x := (R.deck i k x).prodMap (S.deck i k x)
  overlap a x := (R.overlap a x).prodMap (S.overlap a x)

@[simp] theorem cast_fst {i j : A.Chart} (h : i = j) (p : F i × G i) :
    (nativeFibreCast (fun k => F k × G k) h p).1 = nativeFibreCast F h p.1 := by cases h; rfl
@[simp] theorem cast_snd {i j : A.Chart} (h : i = j) (p : F i × G i) :
    (nativeFibreCast (fun k => F k × G k) h p).2 = nativeFibreCast G h p.2 := by cases h; rfl

def laws (RL : GG29Construction.TransportLaws A AL F R)
    (SL : GG29Construction.TransportLaws A AL G S) :
    GG29Construction.TransportLaws A AL (fun i => F i × G i) (transport A F G R S) where
  identity := by
    intro i x hx p
    apply Prod.ext
    · simpa only [transport,ContinuousLinearMap.coe_prodMap',Prod.map,cast_fst] using RL.identity i x hx p.1
    · simpa only [transport,ContinuousLinearMap.coe_prodMap',Prod.map,cast_snd] using SL.identity i x hx p.2
  inverse := by
    intro a x hx p
    apply Prod.ext
    · simpa only [transport,ContinuousLinearMap.coe_prodMap',Prod.map,cast_fst] using RL.inverse a x hx p.1
    · simpa only [transport,ContinuousLinearMap.coe_prodMap',Prod.map,cast_snd] using SL.inverse a x hx p.2
  compose := by
    intro a b h x hx hy p
    apply Prod.ext
    · simpa only [transport,ContinuousLinearMap.coe_prodMap',Prod.map,cast_fst] using RL.compose a b h x hx hy p.1
    · simpa only [transport,ContinuousLinearMap.coe_prodMap',Prod.map,cast_snd] using SL.compose a b h x hx hy p.2
  deckArrow := by
    intro i k x hx p
    apply Prod.ext
    · simpa only [transport,ContinuousLinearMap.coe_prodMap',Prod.map,cast_fst] using RL.deckArrow i k x hx p.1
    · simpa only [transport,ContinuousLinearMap.coe_prodMap',Prod.map,cast_snd] using SL.deckArrow i k x hx p.2
  deck_zero := by
    intro i x hx p
    exact Prod.ext (RL.deck_zero i x hx p.1) (SL.deck_zero i x hx p.2)
  deck_add := by
    intro i k l x hx p
    exact Prod.ext (RL.deck_add i k l x hx p.1) (SL.deck_add i k l x hx p.2)

theorem overlap_smooth
    (hR : ∀ a : A.Arrow, ContDiffOn ℝ ∞ (R.overlap a) (A.arrowDomain a))
    (hS : ∀ a : A.Arrow, ContDiffOn ℝ ∞ (S.overlap a) (A.arrowDomain a))
    (a : A.Arrow) : ContDiffOn ℝ ∞ ((transport A F G R S).overlap a) (A.arrowDomain a) :=
  (ContinuousLinearMap.prodMapL ℝ (F (A.sourceChart a)) (F (A.targetChart a))
    (G (A.sourceChart a)) (G (A.targetChart a))).contDiff.comp_contDiffOn ((hR a).prodMk (hS a))

open P038NativePacket

@[simp] theorem sum_fst {ι : Type*} [Fintype ι] (i : A.Chart) (f : ι → F i × G i) :
    (∑ k, f k).1 = ∑ k, (f k).1 :=
  map_sum (ContinuousLinearMap.fst ℝ (F i) (G i)) f Finset.univ

@[simp] theorem sum_snd {ι : Type*} [Fintype ι] (i : A.Chart) (f : ι → F i × G i) :
    (∑ k, f k).2 = ∑ k, (f k).2 :=
  map_sum (ContinuousLinearMap.snd ℝ (F i) (G i)) f Finset.univ

theorem average_fst (i : A.Chart) (f : A.Model → F i × G i) (x : A.Model) :
    (average A (fun j => F j × G j) (transport A F G R S) i f x).1 =
      average A F R i (fun z => (f z).1) x := by
  classical
  letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
  by_cases hx : x ∈ A.domain i
  · simp [average,averageRaw,hx,transport]
  · simp [average,hx]

theorem average_snd (i : A.Chart) (f : A.Model → F i × G i) (x : A.Model) :
    (average A (fun j => F j × G j) (transport A F G R S) i f x).2 =
      average A G S i (fun z => (f z).2) x := by
  classical
  letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
  by_cases hx : x ∈ A.domain i
  · simp [average,averageRaw,hx,transport]
  · simp [average,hx]

def packetFst (i : A.Chart) (K : Set A.Model) :
    compactPackets A (fun j => F j × G j) (transport A F G R S) i K →ₗ[ℝ]
      compactPackets A F R i K where
  toFun p := ⟨fun x => (p.val x).1,p.property.1.fst,
    fun x hx => congrArg Prod.fst (p.property.2.1 x hx),
    fun k x hx => congrArg Prod.fst (p.property.2.2 k x hx)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def packetSnd (i : A.Chart) (K : Set A.Model) :
    compactPackets A (fun j => F j × G j) (transport A F G R S) i K →ₗ[ℝ]
      compactPackets A G S i K where
  toFun p := ⟨fun x => (p.val x).2,p.property.1.snd,
    fun x hx => congrArg Prod.snd (p.property.2.1 x hx),
    fun k x hx => congrArg Prod.snd (p.property.2.2 k x hx)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end P038.NativeProductTransport

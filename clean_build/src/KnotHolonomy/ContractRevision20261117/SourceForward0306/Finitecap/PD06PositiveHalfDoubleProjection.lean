import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PositiveHalfCutBoundaryChain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 GC01 DG01 DG01.RationalCap
set_option warningAsError true
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
def qproj (T : Set Y) (k : ℕ) := ((integralRelativeChainSequence T).g.f k).hom
theorem qproj_nat (a : C(X,Y)) {S : Set X} {T : Set Y} (ha : MapsTo a S T) (k : ℕ) (v : Chain k X) :
    ((integralRelativeChainMap a ha).f k).hom (qproj S k v) = qproj T k (((integralSingularChainMap a).f k).hom v) :=
  ConcreteCategory.congr_hom (congrArg (fun f => HomologicalComplex.Hom.f f k) (original_integral_π_nat a ha)) v
theorem qproj_inRange (T : Set Y) (a : C(X,Y)) (ha : ∀ x,a x ∈ T) (k : ℕ) (v : Chain k X) :
    qproj T k (((integralSingularChainMap a).f k).hom v) = 0 := by
  let f : C(X,T) := ⟨fun x => ⟨a x,ha x⟩,a.continuous.subtype_mk _⟩
  have fac (w : Chain k X) : ((integralSingularChainMap a).f k).hom w =
      ((integralSingularChainMap (singularSubspaceInclusion T)).f k).hom (((integralSingularChainMap f).f k).hom w) :=
    ConcreteCategory.congr_hom (congrArg (fun m => HomologicalComplex.Hom.f m k) (integralSingularChainMap_comp f (singularSubspaceInclusion T))) w
  rw [fac]
  exact ConcreteCategory.congr_hom (congrArg (fun m => HomologicalComplex.Hom.f m k) (integralRelativeChainSequence T).zero) _
variable (B : Set X) (G : C(V 4,X)) (C : Set (GC01.Double B))
local notation "A" => cutDenom B ((inclusion B true) ⁻¹' C)
local notation "D" => range (inclusion B false) ∪ Cᶜ
def physicalIncl : C(X,GC01.Double B) := ⟨inclusion B true,inclusion_continuous B true⟩
theorem physicalIncl_cut_mapsTo : MapsTo (physicalIncl B) (A) (D) := by
  intro z hz;rcases hz with hb|ho
  · exact Or.inl ⟨z,(inclusion_eq_iff B false true z z).mpr ⟨rfl,Or.inr hb⟩⟩
  · exact Or.inr ho
def cutShadowMap {Y : Type} [TopologicalSpace Y] (N C : Set Y) := integralRelativeChainMap (ContinuousMap.id Y)
  (show MapsTo (ContinuousMap.id Y) Cᶜ (N ∪ Cᶜ) from fun _ h => Or.inr h)
def cutUpperMap := integralRelativeChainMap (physicalIncl B) (physicalIncl_cut_mapsTo B C)
def doubleProjChain (β : ℤ) := qproj Cᶜ 4 (β • twoCopyCube (capShellMaps B G))
def capProjChain (β : ℤ) := qproj (A) 4 (β • ((integralSingularChainMap G).f 4).hom fourActual)
def doubleCutRead (β : ℤ) : (integralRelativeChains (D)).X 4 :=
  ((cutShadowMap (range (inclusion B false)) C).f 4).hom (doubleProjChain B G C β)
def upperCutRead (β : ℤ) : (integralRelativeChains (D)).X 4 :=
  ((cutUpperMap B C).f 4).hom (capProjChain B G C β)
private theorem signedProjectionIdentity {W X Y : Type} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
    (T dest : Set Y) (subspace : Set X) (g : C(W,X)) (k : C(X,Y)) (f : C(W,Y))
    (hC : MapsTo (ContinuousMap.id Y) T dest) (hk : MapsTo k subspace dest) (hf : ∀ y,f y ∈ dest)
    (j : ℕ) (v : Chain j W) (β : ℤ) :
    ((integralRelativeChainMap (ContinuousMap.id Y) hC).f j).hom (qproj T j
      (β • (((integralSingularChainMap (k.comp g)).f j).hom v - ((integralSingularChainMap f).f j).hom v))) =
    ((integralRelativeChainMap k hk).f j).hom (qproj subspace j (β • ((integralSingularChainMap g).f j).hom v)) := by
  rw [qproj_nat,qproj_nat,integralSingularChainMap_id]
  change qproj dest j (β • (_-_)) = qproj dest j (((integralSingularChainMap k).f j).hom (β • _))
  rw [map_zsmul,map_zsmul,map_zsmul,map_sub,qproj_inRange dest f hf j v,sub_zero]
  have fac := ConcreteCategory.congr_hom (congrArg (fun m => HomologicalComplex.Hom.f m j) (integralSingularChainMap_comp g k)) v
  exact congrArg (fun a => β • qproj dest j a) fac
theorem clean_signedDoubleCut_is_upperHalf (β : ℤ) :
    doubleCutRead B G C β = upperCutRead B G C β :=
  signedProjectionIdentity Cᶜ (D) (A) G (physicalIncl B) (capShellMaps B G false)
    (fun _ h => Or.inr h) (physicalIncl_cut_mapsTo B C) (fun y => Or.inl ⟨G y,rfl⟩) 4 fourActual β
#print axioms clean_signedDoubleCut_is_upperHalf
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06

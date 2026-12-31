import KnotHolonomy.ProofExecution20261113.OriginalSplitNormalChangesRestrictToSmoothFourCoordinateChanges
import KnotHolonomy.ProofExecution20261113.OriginalActualNormalFramesGiveSmoothBaseAndCircleChanges

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionOrientedNormalFrame
open KnotHolonomy.Dots.Development.SingularAnalysis
open CompatibleCover NormalCone
open ASDAdjoint

open private blockSplit from
  KnotHolonomy.ProofExecution20261113.OriginalSeamParametersCarryTheirOrderedNormalDisk
open private identifyBlocks splitCovered from
  KnotHolonomy.ProofExecution20261113.OriginalSplitNormalChangesRestrictToSmoothFourCoordinateChanges

namespace KnotHolonomy.ProofExecution20261113.OriginalEqualUniformizingPointsDetermineBothNormalCoordinates

/-- The ordered four coordinates are inverse to the two projections.
In particular the second coordinate block is the covered vector itself. -/
private theorem readBlocks (x u : Model 2) :
    let t : Model 4 := WithLp.toLp 2 ![x 0, x 1, u 0, u 1]
    ASDGeometry.baseCoordinates t = x ∧ ASDGeometry.normalProjection t = u := by
  intro t
  have ht : (ASDGeometry.baseCoordinates t, ASDGeometry.normalProjection t) = (x, u) :=
    (congrFun identifyBlocks t).symm.trans (blockSplit.apply_symm_apply (x, u))
  exact ⟨congrArg Prod.fst ht, congrArg Prod.snd ht⟩

/-- Equality of ordered normal pairs is computed before specializing the
fibers to the quotient bundle. No reduction of the quotient is needed. -/
private theorem equalPairs {B : Type} (E : B → Type)
    (f g : ∀ p, Model 2 → E p) (p q : B) (u v : Model 2) :
    ((⟨q, g q v⟩ : TotalSpace (Model 2) E) = ⟨p, f p u⟩ ↔
      q = p ∧ g p v = f p u) := by
  constructor
  · intro e
    have h : q = p := congrArg (fun r : TotalSpace (Model 2) E => r.proj) e
    subst q
    exact ⟨rfl, TotalSpace.mk_inj.mp e⟩
  · rintro ⟨rfl, he⟩
    exact TotalSpace.mk_inj.mpr he

private theorem readPair {B : Type} (E : B → Type)
    (f g : ∀ p, Model 2 → E p) (r s : ∀ p, E p → Model 2)
    (p q : B) (u v : Model 2)
    (hr : r p (f p u) = u) (hs : s q (g q v) = v)
    (he : q = p) (hv : g p v = f p u) :
    v = s p (f p u) ∧ u = r q (g q v) := by
  subst q
  exact ⟨hs.symm.trans (congrArg (s p) hv), hr.symm.trans (congrArg (r p) hv.symm)⟩

set_option maxHeartbeats 2500000 in
/-- Compare in the total space before reading a fiber. The base equality
is used only to move a fixed formula for a normal vector, so there is no
choice of an identification of two different fibers. -/
private theorem normalPairEquality :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (a b p q : Completion.Surface d) (u v : Model 2),
    p ∈ localBaseSet d a → q ∈ localBaseSet d b →
    ((⟨q, normalVector d b q v⟩ : NormalTotal d) =
      ⟨p, normalVector d a p u⟩ ↔
      q = p ∧ normalVector d b p v = normalVector d a p u) ∧
    (q = p → normalVector d b p v = normalVector d a p u →
      v = normalCoordinates d b p (normalVector d a p u) ∧
      u = normalCoordinates d a q (normalVector d b q v)) := by
  intro K d G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  intro a b p q u v hp hq
  exact ⟨equalPairs (CompletedNormalFiber d) (fun p t => normalVector d a p t) (fun p t => normalVector d b p t)
    p q u v, readPair (CompletedNormalFiber d) (fun p t => normalVector d a p t) (fun p t => normalVector d b p t)
    (fun p t => normalCoordinates d a p t) (fun p t => normalCoordinates d b p t) p q u v
    ((normalCoordinates_spec d a p hp).1 u) ((normalCoordinates_spec d b q hq).1 v)⟩

private theorem replaceBlocks {X : Type} (L : Model 2 → Model 2 → X)
    {t : Model 4} {x u : Model 2}
    (hx : ASDGeometry.baseCoordinates t = x) (hu : ASDGeometry.normalProjection t = u) :
    L (ASDGeometry.baseCoordinates t) (ASDGeometry.normalProjection t) = L x u :=
  (congrArg (fun z => L z (ASDGeometry.normalProjection t)) hx).trans (congrArg (L x) hu)

set_option maxHeartbeats 3000000 in
/-- Recover the actual tube inverse at a packed point and certify that
the surface coordinates are inside the original partial chart. -/
private theorem readPackedPoint :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (I : Completion.Ambient d → NormalTotal d) (U : Set (Completion.Ambient d))
    (W : Completion.Surface d → Set (Model 2))
    (D' : Completion.Surface d → ASDGeometry.AdaptedNormalChart G),
    (∀ y ∈ U, F (I y) = y) →
    (∀ a, W a ⊆ (surfaceChart d a).source) →
    (∀ a, (D' a).chart.target ⊆ U ∧
      ∀ t ∈ (D' a).chart.source,
        ASDGeometry.baseCoordinates t ∈ W a ∧
        let p := surfaceChart d a (ASDGeometry.baseCoordinates t)
        I ((D' a).chart t) = ⟨p, normalVector d a p (ASDGeometry.normalProjection t)⟩) →
    ∀ (a : Completion.Surface d) (x u : Model 2),
      let A : Model 4 := WithLp.toLp 2 ![x 0, x 1, u 0, u 1]
      let C := D' a
      let S := surfaceChart d a
      A ∈ C.chart.source →
      x ∈ W a ∧ x ∈ S.source ∧ S x ∈ localBaseSet d a ∧
      C.chart A ∈ U ∧
      I (C.chart A) = ⟨S x, normalVector d a (S x) u⟩ ∧
      F ⟨S x, normalVector d a (S x) u⟩ = C.chart A := by
  intro K d G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  intro F I U W D' hF hW hD a x u A C S hA
  have hx : ASDGeometry.baseCoordinates A = x := (readBlocks x u).1
  have hu : ASDGeometry.normalProjection A = u := (readBlocks x u).2
  have hmem : x ∈ W a := (congrArg (fun z => z ∈ W a) hx).mp (((hD a).2 A hA).1)
  let L : Model 2 → Model 2 → NormalTotal d := fun y v =>
    ⟨S y, normalVector d a (S y) v⟩
  have hr : I (C.chart A) = L (ASDGeometry.baseCoordinates A)
      (ASDGeometry.normalProjection A) := ((hD a).2 A hA).2
  have hread : I (C.chart A) = L x u :=
    hr.trans (replaceBlocks L (t := A) hx hu)
  have hs : x ∈ S.source := hW a hmem
  have ht : S.target = localBaseSet d a := (surfaceChart_spec d a).1
  have hy : C.chart A ∈ U := (hD a).1 (C.chart.map_source hA)
  exact ⟨hmem, hs, ht ▸ S.map_source hs, hy, hread,
    (congrArg F hread.symm).trans (hF _ hy)⟩

/-- Work with two functions and their domains. No geometric structure on
the codomain enters the substitution of a rotated normal coordinate. -/
private theorem rotatedPoints {X : Type}
    (A B : Model 4 → X) (P Q : Set (Model 4))
    (pack : Model 2 → Model 2 → Model 4)
    (ν : ℕ) (V : OpenPartialHomeomorph (Model 2 × Model 2) (Model 2 × Model 2))
    (h : Model 2 → Circle)
    (hrot : ∀ p ∈ V.source, (V p).2 = normalRotation (h p.1) p.2)
    (hphys : ∀ p ∈ V.source,
      pack p.1 (coverMap ν p.2) ∈ P →
      pack (V p).1 (coverMap ν (V p).2) ∈ Q →
      B (pack (V p).1 (coverMap ν (V p).2)) = A (pack p.1 (coverMap ν p.2))) :
    (∀ p ∈ V.source,
      let x := pack p.1 (coverMap ν p.2)
      let y := pack (V p).1 (normalRotation (h p.1 ^ ν) (coverMap ν p.2))
      x ∈ P → y ∈ Q → B y = A x) ∧
    (∀ p ∈ V.target,
      let x := pack (V.symm p).1 (coverMap ν (V.symm p).2)
      let y := pack p.1 (coverMap ν p.2)
      x ∈ P → y ∈ Q → A x = B y) := by
  constructor
  · intro p hp x y hx hy
    have hcov : coverMap ν (V p).2 = normalRotation (h p.1 ^ ν) (coverMap ν p.2) :=
      by rw [hrot p hp, coverMap_rotation]
    have he : pack (V p).1 (coverMap ν (V p).2) = y :=
      congrArg (pack (V p).1) hcov
    exact (congrArg B he.symm).trans
      (hphys p hp hx ((congrArg (fun z => z ∈ Q) he).mpr hy))
  · intro p hp x y hx hy
    have he : pack (V (V.symm p)).1 (coverMap ν (V (V.symm p)).2) = y :=
      congrArg (fun q : Model 2 × Model 2 => pack q.1 (coverMap ν q.2)) (V.right_inv hp)
    exact (hphys (V.symm p) (V.map_target hp) hx
      ((congrArg (fun z => z ∈ Q) he).mpr hy)).symm.trans (congrArg B he)

/-- Compare images via an inverse and then use a forward evaluator. -/
private theorem imageCriterion {X Y : Type} {P : Prop}
    (I : X → Y) (F : Y → X) {x y : X} {p q : Y}
    (hx : I x = p) (hy : I y = q) (hp : F p = x) (hq : F q = y)
    (he : q = p ↔ P) : y = x ↔ P :=
  ⟨fun h => he.mp (hy.symm.trans ((congrArg I h).trans hx)),
    fun h => hq.symm.trans ((congrArg F (he.mpr h)).trans hp)⟩

set_option maxHeartbeats 6000000 in
/-- On the true chart domains, equality in the ambient space is equivalent
to equality of the base points and the two normal vectors at that base.
The inverse and forward coordinate tests both include the zero section. -/
theorem equalUniformizingPointsDetermineBothNormalCoordinates :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (W : Completion.Surface d → Set (Model 2))
    (D' : Completion.Surface d → ASDGeometry.AdaptedNormalChart G),
    (∀ y ∈ T.target, F (T.symm y) = y) →
    (∀ a, W a ⊆ (surfaceChart d a).source) →
    (∀ a, (D' a).chart.target ⊆ T.target ∧
      ∀ t ∈ (D' a).chart.source,
        ASDGeometry.baseCoordinates t ∈ W a ∧
        let p := surfaceChart d a (ASDGeometry.baseCoordinates t)
        T.symm ((D' a).chart t) = ⟨p, normalVector d a p (ASDGeometry.normalProjection t)⟩) →
    let pack := fun x v : Model 2 =>
      (WithLp.toLp 2 ![x 0, x 1, v 0, v 1] : Model 4)
    ∀ a b : Completion.Surface d,
      let S := surfaceChart d a
      let R := surfaceChart d b
      let C := D' a
      let C' := D' b
      (∀ x u : Model 2, pack x u ∈ C.chart.source →
        ASDGeometry.baseCoordinates (C.chart.symm (C.chart (pack x u))) = x ∧
        ASDGeometry.normalProjection (C.chart.symm (C.chart (pack x u))) = u ∧
        (⟨S x, normalVector d a (S x) u⟩ : NormalTotal d) ∈ T.source ∧
        F ⟨S x, normalVector d a (S x) u⟩ = C.chart (pack x u)) ∧
      (∀ x y u v : Model 2,
        let A := pack x u
        let B := pack y v
        A ∈ C.chart.source → B ∈ C'.chart.source →
        (C'.chart B = C.chart A ↔ R y = S x ∧
          normalVector d b (S x) v = normalVector d a (S x) u)) ∧
      (∀ (ν : ℕ)
        (V : OpenPartialHomeomorph (Model 2 × Model 2) (Model 2 × Model 2))
        (h : Model 2 → Circle),
        (∀ p ∈ V.source, (V p).2 = normalRotation (h p.1) p.2) →
        (∀ p ∈ V.source, R (V p).1 = S p.1 ∧
          normalVector d b (S p.1) (coverMap ν (V p).2) =
            normalVector d a (S p.1) (coverMap ν p.2)) →
        (∀ p ∈ V.source,
          let A := pack p.1 (coverMap ν p.2)
          let B := pack (V p).1 (normalRotation (h p.1 ^ ν) (coverMap ν p.2))
          A ∈ C.chart.source → B ∈ C'.chart.source → C'.chart B = C.chart A) ∧
        (∀ p ∈ V.target,
          let A := pack (V.symm p).1 (coverMap ν (V.symm p).2)
          let B := pack p.1 (coverMap ν p.2)
          A ∈ C.chart.source → B ∈ C'.chart.source → C.chart A = C'.chart B)) ∧
      ∀ (ν : ℕ) (z w : Model 4),
        z ∈ ASDGeometry.uniformizingSource G ν C →
        w ∈ ASDGeometry.uniformizingSource G ν C' →
        let x := ASDGeometry.baseCoordinates z
        let y := ASDGeometry.baseCoordinates w
        let u := coverMap ν (ASDGeometry.normalProjection z)
        let v := coverMap ν (ASDGeometry.normalProjection w)
        x ∈ W a ∧ y ∈ W b ∧ x ∈ S.source ∧ y ∈ R.source ∧
        (ASDGeometry.uniformizingMap G ν C' w = ASDGeometry.uniformizingMap G ν C z ↔
          R y = S x ∧ normalVector d b (S x) v = normalVector d a (S x) u) ∧
        (ASDGeometry.uniformizingMap G ν C' w = ASDGeometry.uniformizingMap G ν C z →
          S x ∈ localBaseSet d b ∩ localBaseSet d a ∧
          R y ∈ localBaseSet d a ∩ localBaseSet d b ∧
          y = R.symm (S x) ∧ x = S.symm (R y) ∧
          v = normalCoordinates d b (S x) (normalVector d a (S x) u) ∧
          u = normalCoordinates d a (R y) (normalVector d b (R y) v) ∧
          T.symm (ASDGeometry.uniformizingMap G ν C' w) =
            ⟨S x, normalVector d a (S x) u⟩ ∧
          T.symm (ASDGeometry.uniformizingMap G ν C z) =
            ⟨R y, normalVector d b (R y) v⟩) := by
  intro K d G _
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  let _ := G.surfaceT2
  let _ := G.surfaceSecondCountable
  let _ := normalFiberBundle d
  let _ := normalVectorBundle d
  intro F T W D' hF hW hD pack a b S R C C'
  let I : Completion.Ambient d → NormalTotal d := fun r => T.symm r
  have hread := readPackedPoint d F I T.target W D' hF hW hD
  have hpoint (x u : Model 2) (hA : pack x u ∈ C.chart.source) :
      ASDGeometry.baseCoordinates (C.chart.symm (C.chart (pack x u))) = x ∧
      ASDGeometry.normalProjection (C.chart.symm (C.chart (pack x u))) = u ∧
      (⟨S x, normalVector d a (S x) u⟩ : NormalTotal d) ∈ T.source ∧
      F ⟨S x, normalVector d a (S x) u⟩ = C.chart (pack x u) := by
    have ha := hread a x u hA
    have he : C.chart.symm (C.chart (pack x u)) = pack x u := C.chart.left_inv hA
    have hs : I (C.chart (pack x u)) ∈ T.source :=
      T.toPartialEquiv.map_target' ha.2.2.2.1
    have hm := congrArg (fun r => r ∈ T.source) ha.2.2.2.2.1
    exact ⟨(congrArg ASDGeometry.baseCoordinates he).trans (readBlocks x u).1,
      (congrArg (fun t => ASDGeometry.normalProjection t) he).trans (readBlocks x u).2,
      hm.mp hs, ha.2.2.2.2.2⟩
  have hcriterion (x y u v : Model 2)
      (hA : pack x u ∈ C.chart.source) (hB : pack y v ∈ C'.chart.source) :
      C'.chart (pack y v) = C.chart (pack x u) ↔
        R y = S x ∧ normalVector d b (S x) v = normalVector d a (S x) u := by
    have ha := hread a x u hA
    have hb := hread b y v hB
    have he := (normalPairEquality d a b (S x) (R y) u v ha.2.2.1 hb.2.2.1).1
    exact imageCriterion I F ha.2.2.2.2.1 hb.2.2.2.2.1 ha.2.2.2.2.2 hb.2.2.2.2.2 he
  refine ⟨hpoint, hcriterion, ?_, ?_⟩
  · intro ν V h hrot hvec
    refine rotatedPoints (fun t => C.chart t) (fun t => C'.chart t)
      C.chart.source C'.chart.source pack ν V h hrot ?_
    intro p hp ha hb
    exact (hcriterion p.1 (V p).1 (coverMap ν p.2) (coverMap ν (V p).2) ha hb).mpr
      (hvec p hp)
  intro ν z w hz hw x y u v
  have hzpack : ASDGeometry.normalUniformizingCoordinates ν z = pack x u :=
    splitCovered ν z
  have hwpack : ASDGeometry.normalUniformizingCoordinates ν w = pack y v :=
    splitCovered ν w
  have hA : pack x u ∈ C.chart.source :=
    (congrArg (fun t => t ∈ C.chart.source) hzpack).mp hz
  have hB : pack y v ∈ C'.chart.source :=
    (congrArg (fun t => t ∈ C'.chart.source) hwpack).mp hw
  have hza : ASDGeometry.uniformizingMap G ν C z = C.chart (pack x u) :=
    congrArg (fun r => C.chart r) hzpack
  have hwb : ASDGeometry.uniformizingMap G ν C' w = C'.chart (pack y v) :=
    congrArg (fun r => C'.chart r) hwpack
  have hc := hcriterion x y u v hA hB
  have hiff : ASDGeometry.uniformizingMap G ν C' w = ASDGeometry.uniformizingMap G ν C z ↔
      R y = S x ∧ normalVector d b (S x) v = normalVector d a (S x) u :=
    ⟨fun e => hc.mp (hwb.symm.trans (e.trans hza)),
      fun h => hwb.trans ((hc.mpr h).trans hza.symm)⟩
  have ha := hread a x u hA
  have hb := hread b y v hB
  refine ⟨ha.1, hb.1, ha.2.1, hb.2.1, hiff, ?_⟩
  intro heq
  have hbase : R y = S x := (hiff.mp heq).1
  have hp := ha.2.2.1
  have hq := hb.2.2.1
  have hvu := (normalPairEquality d a b (S x) (R y) u v hp hq).2
    hbase (hiff.mp heq).2
  have hy : y = R.symm (S x) :=
    (R.left_inv hb.2.1).symm.trans (congrArg (fun p => R.symm p) hbase)
  have hx : x = S.symm (R y) :=
    (S.left_inv ha.2.1).symm.trans (congrArg (fun p => S.symm p) hbase.symm)
  have hpa : S x ∈ localBaseSet d b :=
    (congrArg (fun p => p ∈ localBaseSet d b) hbase).mp hq
  have hqb : R y ∈ localBaseSet d a :=
    (congrArg (fun p => p ∈ localBaseSet d a) hbase).mpr hp
  exact ⟨⟨hpa, hp⟩, ⟨hqb, hq⟩, hy, hx, hvu.1, hvu.2,
    (congrArg I (heq.trans hza)).trans ha.2.2.2.2.1,
    (congrArg I (heq.symm.trans hwb)).trans hb.2.2.2.2.1⟩

end KnotHolonomy.ProofExecution20261113.OriginalEqualUniformizingPointsDetermineBothNormalCoordinates

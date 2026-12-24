import ZFF.RecordMatch

/-!
# Lower injection for finite records

A probe point carries one list of vertices, and marker points carry a
colour index. The only separation assumption used for tuples is that
a *single* vertex can be isolated against an arbitrary finite list.
This yields an equivariant injection on arbitrary finite sets of lists.
-/

namespace ZFF.Graph.FreshAction

universe u v w z t

variable {G : Type u} {W : Type v} {X : Type w} {C : Type z}
variable (P : FreshAction G W X C) (U : W → Prop) (I : Type t)

/-- V is the old region from which all probes may be selected. U is the
expanded region on which records are encoded. -/
structure ProbeData where
  V : W → Prop
  isolate : ∀ w, U w → ∀ L : List W, ∃ z, V z ∧ ∀ v ∈ L, (P.edge z v ↔ w = v)
  probe : X → List W → Prop
  realize : ∀ L, (∀ v ∈ L, V v) → ∃ x, probe x L
  unique : ∀ x d e, probe x d → probe x e → d = e
  probe_map : ∀ g x d, probe (P.point g x) (d.map (P.vertex g)) ↔ probe x d
  marker : I → X → Prop
  inhabited : ∀ i, ∃ x, marker i x
  disjoint : ∀ i j x, marker i x → marker j x → i = j
  separate : ∀ i x z, marker i x → ¬ probe x z
  marker_map : ∀ g i x, marker i (P.point g x) ↔ marker i x

variable {P U I}

def hits (P : FreshAction G W X C) : List W → List W → Prop
  | [], [] => True
  | z :: zs, v :: vs => P.edge z v ∧ hits P zs vs
  | _, _ => False

theorem hits_map (g : G) (zs vs : List W) :
    P.hits (zs.map (P.vertex g)) (vs.map (P.vertex g)) ↔ P.hits zs vs := by
  induction zs generalizing vs with
  | nil => cases vs <;> simp [hits]
  | cons z zs ih =>
    cases vs with
    | nil => simp [hits]
    | cons v vs => simp [hits, P.edge_map, ih]

namespace ProbeData
variable (D : P.ProbeData U I)

/-- A test distinguishing one tuple from all other tuples over L. -/
theorem isolate_list (L : List W) (vs : List W) (ok : ∀ v ∈ vs, U v) :
    ∃ zs, (∀ v ∈ zs, D.V v) ∧
      ∀ ds : List W, (∀ v ∈ ds, v ∈ L) → (P.hits zs ds ↔ vs = ds) := by
  induction vs with
  | nil =>
    refine ⟨[], by simp, ?_⟩
    intro ds _
    cases ds <;> simp [hits]
  | cons v vs ih =>
    obtain ⟨z, hz, test⟩ := D.isolate v (ok v (List.mem_cons.mpr (.inl rfl))) L
    obtain ⟨zs, good, tail⟩ := ih (fun u hu => ok u (List.mem_cons.mpr (.inr hu)))
    refine ⟨z :: zs, ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | h
      · exact hz
      · exact good u h
    · intro ds sub
      cases ds with
      | nil => simp [hits]
      | cons w ds =>
        have head := test w (sub w (List.mem_cons.mpr (.inl rfl)))
        have rest := tail ds (fun u hu => sub u (List.mem_cons.mpr (.inr hu)))
        simp only [hits, head, rest, List.cons.injEq]

def encode (r : Record W I) (x : X) : Prop :=
  (∃ zs vs, D.probe x zs ∧ r.names vs ∧ P.hits zs vs) ∨
  (∃ i, r.tag i ∧ D.marker i x)

theorem encode_map (g : G) (r : Record W I) (x : X) :
    D.encode (r.map (P.vertex g)) (P.point g x) ↔ D.encode r x := by
  constructor
  · rintro (⟨zs, _, hp, ⟨vs, hv, rfl⟩, h⟩ | ⟨i, hi, hm⟩)
    · let ds := zs.map (P.vertex (P.inv g))
      have eq : ds.map (P.vertex g) = zs := by
        unfold ds
        rw [List.map_map, show P.vertex g ∘ P.vertex (P.inv g) = id from
          funext (P.vertex_right g), List.map_id]
      rw [← eq] at hp h
      exact .inl ⟨ds, vs, (D.probe_map g x ds).mp hp, hv, (hits_map g ds vs).mp h⟩
    · exact .inr ⟨i, hi, (D.marker_map g i x).mp hm⟩
  · rintro (⟨zs, vs, hp, hv, h⟩ | ⟨i, hi, hm⟩)
    · exact .inl ⟨_, _, (D.probe_map g x zs).mpr hp, ⟨vs,hv,rfl⟩, (hits_map g zs vs).mpr h⟩
    · exact .inr ⟨i, hi, (D.marker_map g i x).mpr hm⟩

theorem encode_supported (r : Record W I) : ∃ L, P.supports (D.encode r) L := by
  obtain ⟨es, he⟩ := r.finite
  refine ⟨es.flatten, ?_⟩
  intro g hg x
  have fixed : ∀ e, r.names e → e.map (P.vertex g) = e := by
    intro e h
    apply Eq.trans _ (List.map_id e)
    exact List.map_congr_left (fun v hv => hg v (List.mem_flatten.mpr ⟨e, he e h, hv⟩))
  have eq : r.map (P.vertex g) = r := by
    refine Record.ext rfl ?_
    intro e
    constructor
    · rintro ⟨d, hd, rfl⟩
      rw [fixed d hd]
      exact hd
    · exact fun hd => ⟨e, hd, fixed e hd⟩
  have te := D.encode_map g r x
  rw [eq] at te
  exact te

theorem read_marker (r : Record W I) (i : I) (x : X) (hm : D.marker i x) :
    D.encode r x ↔ r.tag i := by
  constructor
  · rintro (⟨zs, _, hp, _, _⟩ | ⟨j,hj,h⟩)
    · exact False.elim (D.separate i x zs hm hp)
    · exact D.disjoint j i x h hm ▸ hj
  · exact fun hi => .inr ⟨i, hi, hm⟩

theorem read_probe (r : Record W I) (x : X) (zs vs : List W) (hp : D.probe x zs)
    (test : ∀ ds, r.names ds → (P.hits zs ds ↔ vs = ds)) :
    D.encode r x ↔ r.names vs := by
  constructor
  · rintro (⟨ds, es, hd, he, hit⟩ | ⟨i, _, hm⟩)
    · have eq := D.unique x ds zs hd hp
      rw [eq] at hit
      rw [(test es he).mp hit]
      exact he
    · exact False.elim (D.separate i x zs hm hp)
  · exact fun h => .inl ⟨zs, vs, hp, h, (test vs h).mpr rfl⟩

theorem recover {r s : Record W I} (vr : ValidRecord U r)
    (same : D.encode r = D.encode s) (vs : List W) (hv : r.names vs) : s.names vs := by
  obtain ⟨es, he⟩ := r.finite
  obtain ⟨ds, hd⟩ := s.finite
  obtain ⟨z, hz, test⟩ := D.isolate_list (es ++ ds).flatten vs (vr vs hv)
  obtain ⟨x, hp⟩ := D.realize z hz
  have hr := D.read_probe r x z vs hp (fun d h => test d (fun u hu =>
    List.mem_flatten.mpr ⟨d,List.mem_append.mpr (.inl (he d h)),hu⟩))
  have hs := D.read_probe s x z vs hp (fun d h => test d (fun u hu =>
    List.mem_flatten.mpr ⟨d,List.mem_append.mpr (.inr (hd d h)),hu⟩))
  rw [same] at hr
  exact hs.mp (hr.mpr hv)

def lower (r : {r : Record W I // ValidRecord U r}) : P.Supported :=
  ⟨D.encode r.val, D.encode_supported r.val⟩

theorem lower_inj : Function.Injective D.lower := by
  intro a b eq
  have h : D.encode a.val = D.encode b.val := congrArg Subtype.val eq
  apply Subtype.ext
  apply Record.ext
  · funext i
    obtain ⟨x, hx⟩ := D.inhabited i
    apply propext
    have ha := D.read_marker a.val i x hx
    rw [h] at ha
    exact ha.symm.trans (D.read_marker b.val i x hx)
  · exact fun e => ⟨D.recover a.property h e, D.recover b.property h.symm e⟩

theorem lower_eq (stable : ∀ g w, U w → U (P.vertex g w)) (g : G)
    (r : {r : Record W I // ValidRecord U r}) :
    D.lower (actRecord (P.vertex g) U (stable g) r) = P.moveSubset g (D.lower r) := by
  apply Subtype.ext
  funext x
  apply propext
  change D.encode (r.val.map (P.vertex g)) x ↔ D.encode r.val (P.point (P.inv g) x)
  have h := D.encode_map g r.val (P.point (P.inv g) x)
  rw [P.point_right] at h
  exact h

end ProbeData

theorem lower_injection (P : FreshAction G W X C) (U : W → Prop) (I : Type t)
    (stable : ∀ g w, U w → U (P.vertex g w)) (D : P.ProbeData U I) :
    ∃ j : {r : Record W I // ValidRecord U r} → P.Supported, Function.Injective j ∧
      ∀ g r, j (actRecord (P.vertex g) U (stable g) r) = P.moveSubset g (j r) :=
  ⟨D.lower, D.lower_inj, D.lower_eq stable⟩

/-- The complete comparison of the one supported power, from local data. -/
theorem supported_power_match (P : FreshAction G W X C) {V : W → Prop} {I : Type t}
    (A : P.Alphabet I) (cover : P.coveredBy V)
    (stable : ∀ g w, V w → V (P.vertex g w)) (D : P.ProbeData (P.expanded V) I) :
    ∃ f : P.Supported → {r : Record W I // ValidRecord (P.expanded V) r},
      Function.Injective f ∧ Function.Surjective f ∧ ∀ g Y,
        f (P.moveSubset g Y) =
          actRecord (P.vertex g) (P.expanded V) (P.expanded_stable stable g) (f Y) :=
  P.match_records A cover stable (P.lower_injection (P.expanded V) I
    (P.expanded_stable stable) D)

end ZFF.Graph.FreshAction

namespace ZFF.Graph

universe u v w z t k

variable {G : Type u} {W : Type v} {C : Type z} {I : Type t} {J : Type k}

namespace Record

def single (tag : J → Prop) (e : List W) : Record W J where
  tag := tag
  names d := d = e
  finite := ⟨[e], fun _ h => List.mem_cons.mpr (.inl h)⟩

theorem valid_single (V : W → Prop) (tag : J → Prop) (e : List W)
    (h : ∀ y ∈ e, V y) : ValidRecord V (single tag e) := by
  intro d hd
  change d = e at hd
  rw [hd]
  exact h

theorem single_inj (tag : J → Prop) {d e : List W}
    (h : single tag d = single tag e) : d = e := by
  have hd : (single tag d).names d := rfl
  rw [h] at hd
  exact hd

theorem single_map (tag : J → Prop) (e : List W) (f : W → W) :
    (single tag e).map f = single tag (e.map f) := by
  refine Record.ext rfl ?_
  intro d
  change (∃ k : List W, k = e ∧ k.map f = d) ↔ d = e.map f
  exact ⟨fun ⟨_,rfl,h⟩ => h.symm, fun h => ⟨e, rfl, h.symm⟩⟩

theorem map_left_inverse (r : Record W J) (f g : W → W)
    (h : ∀ x, g (f x) = x) : (r.map f).map g = r := by
  have left : ∀ e : List W, (e.map f).map g = e := by
    intro e
    rw [List.map_map, show g ∘ f = id from funext h, List.map_id]
  refine Record.ext rfl ?_
  intro e
  constructor
  · rintro ⟨d, ⟨a, ha, rfl⟩, rfl⟩
    rw [left]
    exact ha
  · exact fun he => ⟨e.map f, ⟨e,he,rfl⟩, left e⟩

end Record

namespace FreshAction

variable {V : W → Prop}
variable (P : FreshAction G W {r : Record W J // ValidRecord V r} C)

/-- On a record carrier we can define the designated probe and marker
points explicitly, using two different tags and singleton records. -/
def recordProbes (U : W → Prop) (I : Type t) (j : J)
    (action : ∀ g x, (P.point g x).val = x.val.map (P.vertex g))
    (isolate : ∀ w, U w → ∀ L : List W, ∃ z, V z ∧ ∀ v ∈ L, (P.edge z v ↔ w = v))
    (color : I → C) (inj : Function.Injective color)
    (colors : ∀ i, ∃ w, V w ∧ P.color w = color i) : P.ProbeData U I where
  V := V
  isolate := isolate
  probe x d := x.val = Record.single (fun _ => True) d
  realize d hd := ⟨⟨_, Record.valid_single V _ d hd⟩, rfl⟩
  unique x d e hd he := Record.single_inj _ (hd.symm.trans he)
  probe_map g x d := by
    rw [action, ← Record.single_map]
    constructor
    · intro eq
      have h := congrArg (Record.map (I := J) (P.vertex (P.inv g))) eq
      rw [Record.map_left_inverse _ _ _ (P.vertex_left g),
          Record.map_left_inverse _ _ _ (P.vertex_left g)] at h
      exact h
    · exact fun h => congrArg (Record.map (P.vertex g)) h
  marker i x := ∃ v, x.val = Record.single (fun _ => False) [v] ∧ P.color v = color i
  inhabited i := by
    obtain ⟨v,hv,eq⟩ := colors i
    have h : ∀ w ∈ [v], V w := by simpa using hv
    exact ⟨⟨_, Record.valid_single V _ [v] h⟩, v, rfl, eq⟩
  disjoint i k x hi hk := by
    obtain ⟨v,hv,vi⟩ := hi
    obtain ⟨w,hw,wk⟩ := hk
    have eq := Record.single_inj _ (hv.symm.trans hw)
    have ev : v = w := (List.cons.inj eq).1
    exact inj (vi.symm.trans ((congrArg P.color ev).trans wk))
  separate i x d hm hp := by
    obtain ⟨v,hv,_⟩ := hm
    have eq : False = True := congrArg (fun r : Record W J => r.tag j) (hv.symm.trans hp)
    exact eq.mpr True.intro
  marker_map g i x := by
    rw [action]
    constructor
    · rintro ⟨v,hv,eq⟩
      have h := congrArg (Record.map (I := J) (P.vertex (P.inv g))) hv
      rw [Record.map_left_inverse _ _ _ (P.vertex_left g), Record.single_map] at h
      exact ⟨_, h, (P.color_map (P.inv g) v).trans eq⟩
    · rintro ⟨v,hv,eq⟩
      exact ⟨P.vertex g v, by rw [hv,Record.single_map]; rfl, (P.color_map g v).trans eq⟩

end FreshAction
end ZFF.Graph

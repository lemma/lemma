//! Dense row metadata indexed by the same numeric keys as Core.
//! Empty indexes consume no storage. A failed insertion publishes no key.

use crate::verified::eval::{
    storage::{reserve_index, Stop, Storage},
    table::KeyTable,
};

pub(super) trait RowKey: Copy {
    fn parts(self) -> (usize, usize, usize);
}

impl RowKey for (usize, usize) {
    fn parts(self) -> (usize, usize, usize) {
        (self.0, self.1, 0)
    }
}

impl RowKey for (usize, usize, usize) {
    fn parts(self) -> (usize, usize, usize) {
        self
    }
}

pub(super) struct RowIndex<K, V> {
    keys: Option<KeyTable>,
    values: Vec<V>,
    key: std::marker::PhantomData<K>,
}

impl<K, V> Default for RowIndex<K, V> {
    fn default() -> Self {
        Self {
            keys: None,
            values: Vec::new(),
            key: std::marker::PhantomData,
        }
    }
}

impl<K: RowKey, V> RowIndex<K, V> {
    pub fn values_mut(&mut self) -> &mut [V] {
        &mut self.values
    }

    pub fn len(&self) -> usize {
        self.values.len()
    }

    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    pub fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    pub fn get(&self, key: &K) -> Option<&V> {
        let i = self.keys.as_ref()?.get(key.parts())?;
        Some(&self.values[i])
    }

    pub fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        let i = self.keys.as_ref()?.get(key.parts())?;
        Some(&mut self.values[i])
    }

    fn add(&mut self, host: &mut impl Storage, key: K, value: V) -> Result<usize, Stop> {
        let i = self.values.len();
        reserve_index(host, &mut self.values, i)?;
        let keys = match self.keys.as_mut() {
            Some(keys) => keys,
            None => self.keys.insert(KeyTable::try_new(host)?),
        };
        assert!(
            keys.try_insert(key.parts(), i, host)?,
            "BUG: new row key already present"
        );
        self.values.push(value);
        Ok(i)
    }

    pub fn insert(&mut self, host: &mut impl Storage, key: K, value: V) -> Result<Option<V>, Stop> {
        if let Some(slot) = self.get_mut(&key) {
            return Ok(Some(std::mem::replace(slot, value)));
        }
        self.add(host, key, value)?;
        Ok(None)
    }

    pub fn group(&mut self, host: &mut impl Storage, key: K) -> Result<&mut V, Stop>
    where
        V: Default,
    {
        let i = match self.keys.as_ref().and_then(|keys| keys.get(key.parts())) {
            Some(i) => i,
            None => self.add(host, key, V::default())?,
        };
        Ok(&mut self.values[i])
    }
}

impl<K: RowKey, V> std::ops::Index<&K> for RowIndex<K, V> {
    type Output = V;
    fn index(&self, key: &K) -> &V {
        self.get(key).expect("BUG: missing prepared row metadata")
    }
}

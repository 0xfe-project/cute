const mango = (name, type, c) => ({
  name,
  type,
  colors: {
    'editor.background': c.background,
    'editor.foreground': c.text,
  },
  tokenColors: [
    {
      scope: ['keyword', 'storage', 'support.type'],
      settings: { foreground: c.keyword },
    },
    {
      scope: ['keyword.operator', 'punctuation'],
      settings: { foreground: c.symbol },
    },
    {
      scope: ['entity', 'variable.function', 'support.function'],
      settings: { foreground: c.name },
    },
    {
      scope: ['constant', 'string'],
      settings: { foreground: c.literal },
    },
    {
      scope: ['comment'],
      settings: { foreground: c.symbol, fontStyle: 'italic' },
    },
  ],
});

export const themes = [
  mango('mango-dark', 'dark', {
    background: '#171613',
    text: '#f7f5f0',
    keyword: '#ffb35c',
    name: '#8fdb9f',
    literal: '#ffcf40',
    symbol: '#b3aea2',
  }),
  mango('mango-light', 'light', {
    background: '#fffbee',
    text: '#1d1a12',
    keyword: '#a84300',
    name: '#24743a',
    literal: '#7d5a00',
    symbol: '#76694a',
  }),
];
